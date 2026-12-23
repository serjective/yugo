#!/usr/bin/env python3
"""Run a batch of static i686 Yugo fixtures in one isolated Skopjemu VM.

The virtual CPU always exposes SSE2. Audit scalar code independently.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import sys
import tarfile
import tempfile
import time


def stage_rng(root, manifest, share):
    # The shared-fs initrd has virtio-pci but leaves out the entropy drivers.
    # Read only the two matching modules from the original pinned Alpine input.
    name, digest = next((Path(path).name, sha) for path, sha in manifest["inputs"].items()
                        if Path(path).name.startswith("linux-lts-"))
    source = root / "build/pc-linux32-inputs" / name
    if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Invalid fixture digest for {name}")
    prefix = f"lib/modules/{manifest['release']}/kernel/drivers/char/hw_random/"
    # APK metadata and payload are separate gzip members.
    with gzip.open(source, "rb") as data, tarfile.open(
        fileobj=data, mode="r|", ignore_zeros=True
    ) as archive:
        found = set()
        for entry in archive:
            if entry.name in (prefix + "rng-core.ko.gz", prefix + "virtio-rng.ko.gz"):
                output = Path(entry.name).stem
                (share / output).write_bytes(gzip.decompress(archive.extractfile(entry).read()))
                found.add(output)
                if len(found) == 2:
                    return
    raise ValueError("The i686 fixture lacks the virtio RNG modules")


def run_batch(args):
    root = args.skopjemu.resolve()
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(root / "scripts/os-tests"))
    from test_linux import Guest

    fixture = root / "build/shared-fs-x86-fixture"
    manifest = json.loads((fixture / "manifest.json").read_text())
    if manifest["arch"] != "i686":
        raise ValueError("Expected an i686 shared-fs fixture")
    for name, key in [("kernel", "kernel_sha256"), ("init.cpio", "initrd_sha256")]:
        if hashlib.sha256((fixture / name).read_bytes()).hexdigest() != manifest[key]:
            raise ValueError(f"Invalid fixture digest for {name}")

    with tempfile.TemporaryDirectory(prefix="yugo-i686-") as tmp:
        for index, program in enumerate(args.programs):
            with program.open("rb") as binary:
                header = binary.read(20)
            if header[:6] != b"\x7fELF\x01\x01" or header[16:20] != b"\x02\0\x03\0":
                raise ValueError(f"{program} is not an ELF32 i386 executable")
            # Only these generated names ever enter the guest shell.
            shutil.copyfile(program, Path(tmp) / f"sofia{index}")

        if args.rng:
            stage_rng(root, manifest, Path(tmp))
        command = [
            str(root / "build/release/skopjemu-x86"), "--backend", args.backend,
            "--ram-mib", "512", "--clock", "deterministic", "--deterministic-step-ns", "10",
            "--kernel", str(fixture / "kernel"), "--initrd", str(fixture / "init.cpio"),
            "--append", "console=ttyS0,115200 nokaslr loglevel=4",
            "--rng", "host" if args.rng else "none",
            "--share", "yugo=" + tmp, "--display", "none", "--net", "none",
            "--timeout-ms", "600000",
        ]
        guest = Guest(command)
        try:
            run_commands(guest, args)
            guest.send(b"poweroff -f\n")
            guest.finish()
            if guest.stderr:
                raise RuntimeError(guest.stderr[-600:])
        finally:
            guest.close()


def run_commands(guest, args):
    def prompt(start, timeout):
        deadline = time.monotonic() + timeout
        while b"shared-fs# " not in guest.stdout[start:]:
            guest.pump()
            if (time.monotonic() >= deadline or
                    (guest.process.poll() is not None and not guest.streams) or
                    len(guest.stdout) + len(guest.stderr) > 1048576):
                raise RuntimeError((guest.process.poll(), bytes(guest.stdout[-1200:]),
                                    bytes(guest.stderr[-650:])))

    def check(command, token):
        start = len(guest.stdout)
        guest.send((command + "\n").encode())
        prompt(start, 50)
        output = bytes(guest.stdout[start:]).replace(b"\r", b"")
        if token not in output:
            raise AssertionError(output[-1200:])

    prompt(0, 480)
    check("mkdir /tmp/varna && mount -t virtiofs -o ro yugo /tmp/varna && "
          "cp /tmp/varna/sofia* /tmp/ && chmod 755 /tmp/sofia*; echo MOUNT=$?", b"\nMOUNT=0\n")
    if args.rng:
        check("/bin/busybox insmod /tmp/varna/rng-core.ko default_quality=1000 && "
              "/bin/busybox insmod /tmp/varna/virtio-rng.ko; echo RNG=$?", b"\nRNG=0\n")
    for index, program in enumerate(args.programs):
        check(f"/tmp/sofia{index}; res=$?; echo; echo EXIT=$res",
              f"\nEXIT={args.expected}\n".encode())
        print(f"Skopjemu passed {program.name} (exit {args.expected})", flush=True)
    check("umount /tmp/varna; echo UMOUNT=$?", b"\nUMOUNT=0\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", type=Path, nargs="+")
    parser.add_argument("--skopjemu", type=Path, default=Path.home() / "yugoprog/skopjemu")
    parser.add_argument("--backend", choices=["jit", "interp"], default="jit")
    parser.add_argument("--rng", action="store_true",
                        help="load the guest entropy drivers for getrandom users")
    parser.add_argument("--expected", type=int, default=67)
    run_batch(parser.parse_args())
