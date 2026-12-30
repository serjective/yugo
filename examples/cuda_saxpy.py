"""Run exports of gpu_saxpy.yugo on Linux using the CUDA driver and Python 3."""

import ctypes as c
import json
import struct
import sys
from contextlib import ExitStack
from pathlib import Path


class Cuda:
    """Own one CUDA context and its allocations for this example."""

    def __init__(self, cleanup):
        self.driver = c.CDLL("libcuda.so.1")
        self.cleanup = cleanup
        self.call("cuInit", 0)
        device = c.c_int()
        self.call("cuDeviceGet", c.byref(device), 0)
        context = c.c_void_p()
        self.call("cuCtxCreate_v2", c.byref(context), 0, device)
        cleanup.callback(self.call, "cuCtxDestroy_v2", context)

    def call(self, name, *args):
        status = getattr(self.driver, name)(*args)
        if status:
            message = c.c_char_p()
            self.driver.cuGetErrorString(status, c.byref(message))
            raise RuntimeError(f"{name} failed ({status}) {message.value!r}")

    def load(self, image):
        module = c.c_void_p()
        log = c.create_string_buffer(8192)
        options = (c.c_int * 2)(5, 6)  # CU_JIT_ERROR_LOG_BUFFER and its size
        values = (c.c_void_p * 2)(c.addressof(log), c.sizeof(log))
        try:
            self.call("cuModuleLoadDataEx", c.byref(module), image, 2, options, values)
        except RuntimeError as error:
            if not log.value:
                raise
            raise RuntimeError(log.value.decode(errors="replace")) from error
        self.cleanup.callback(self.call, "cuModuleUnload", module)
        return module

    def upload(self, data):
        address = c.c_uint64()
        size = c.c_size_t(c.sizeof(data))
        self.call("cuMemAlloc_v2", c.byref(address), size)
        self.cleanup.callback(self.call, "cuMemFree_v2", address)
        self.call("cuMemcpyHtoD_v2", address, c.byref(data), size)
        return address

    def download(self, data, address):
        self.call("cuMemcpyDtoH_v2", c.byref(data), address, c.c_size_t(c.sizeof(data)))

    def launch(self, module, entry, args, grid, block):
        kernel = c.c_void_p()
        self.call("cuModuleGetFunction", c.byref(kernel), module, entry["symbols"]["cuda"].encode())
        shared = entry.get("dynamicSharedBytes", 0)
        if shared:
            # CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES
            self.call("cuFuncSetAttribute", kernel, 8, shared)
        record = (c.c_uint32 * 10)()
        address = self.upload(record)
        # The driver copies each parameter from the corresponding host address.
        params = [address, *(c.c_uint32(n) for n in grid)]
        if args is not None:
            params.insert(0, args)
        pointers = (c.c_void_p * len(params))(*(c.addressof(p) for p in params))
        blocks = [(n + b - 1) // b for n, b in zip(grid, block)]
        self.call("cuLaunchKernel", kernel, *blocks, *block, shared, None, pointers, None)
        self.call("cuCtxSynchronize")
        self.download(record, address)
        return tuple(record)


def sarajevo(image, metadata):
    entry = next(e for e in metadata["entries"] if e["name"] == "Main.sarajevo_saxpy")
    layout = entry["arguments"]
    offsets = {f["name"]: f["offset"] for f in layout["fields"]}
    with ExitStack() as cleanup:
        cuda = Cuda(cleanup)
        module = cuda.load(image)
        for count, writable in [(4096, 4096), (67, 256), (67, 66)]:
            # Back the entire final block so a missing edge check is observable.
            capacity = max(count, 256)
            vector = c.c_float * capacity
            x = vector(*(i % 64 for i in range(capacity)))
            y = vector(*([1.0] * capacity))
            xs, ys = cuda.upload(x), cuda.upload(y)
            args = c.create_string_buffer(layout["size"])
            struct.pack_into("<f", args, offsets["a"], 2.0)
            struct.pack_into("<Qq", args, offsets["x"], xs.value, capacity)
            struct.pack_into("<Qq", args, offsets["y"], ys.value, writable)
            record = cuda.launch(module, entry, args, (count, 1, 1), (256, 1, 1))
            cuda.download(y, ys)
            if writable < count:
                site = metadata["traps"][record[1]]
                if (record[0] != 1 or record[2:5] != (writable, 0, 0)
                        or site["message"] != "span index out of bounds"):
                    raise RuntimeError(f"unexpected trap {record}")
                print(f"Bounds trap at thread {record[2]} verified")
            elif record[0]:
                raise RuntimeError(f"unexpected trap {record}")
            for i, actual in enumerate(y):
                expected = 2 * x[i] + 1 if i < min(count, writable) else 1
                if actual != expected:
                    raise RuntimeError(f"y[{i}] is {actual}, expected {expected}")
            print(f"Verified {count} threads, y[33] = {y[33]}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: python3 cuda_saxpy.py saxpy.ptx|saxpy.cubin saxpy.json")
    sarajevo(Path(sys.argv[1]).read_bytes(), json.loads(Path(sys.argv[2]).read_text()))
