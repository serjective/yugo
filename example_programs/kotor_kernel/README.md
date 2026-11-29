# kotor_kernel

A small bare-metal arm64 kernel for QEMU `virt`, in Yugo, without the Yugo runtime
([environments](../../docs/environments.md)).
- **Boot:** it starts at EL1 from `_start` and turns translation on before anything uses an
  atomic.
- **Devices:** it drives the PL011 UART through typed registers, installs the exception
  vectors, and sets up the GICv3 and the virtual timer.
- **Interrupts:** it takes 67 timer interrupts at 1 kHz.
- **Exit:** it exits through semihosting with status 67.

```sh
yugoc build                     # build/debug/kotor_kernel, linked with kernel.ld
yugoc run                       # boots it on QEMU through the manifest's [run] runner
yugoc run --release -- -append trap
```

```
kotor kernel: el1, mmu on
kotor gic: v3, timer interrupt 27
kotor tick 10
kotor tick 20
kotor tick 30
kotor tick 40
kotor tick 50
kotor tick 60
kotor ticks=67 events=67 last=67
```

| File | What it does |
| --- | --- |
| `src/boot.yugo` | The naked `_start` in `.text.boot`: the stack from `kernel.ld`, then `kotor_boot` |
| `src/mmu.yugo` | One static level-1 table of 1 GiB blocks: devices below 0x40000000 as Device-nGnRE, RAM as normal write-back; MAIR, TCR, TTBR0, then SCTLR |
| `src/console.yugo` | PL011 setup and output through `mmio.Register<…, mmio.Direct>`, and a function table the handlers call through |
| `src/interrupts.yugo` | The exception handler, `@no_trap @no_alloc`. On a timer interrupt it acknowledges, counts, records the tick in a `bare.RingBuffer` behind an `arm64.IrqSpinLock`, logs every tenth tick through a `bare.FixedString`, and rearms or stops the timer |
| `src/main.yugo` | `kotor_boot`, then the main loop. It sleeps in `wfi` with interrupts masked, so no tick is lost, and moves events into a heap `bare.Vector`, keeping allocation out of the handler |
| `src/heap.yugo` | A bump heap over a static arena (`bare.Heap`) |
| `src/trap.yugo` | `yugo_env_trap` in Yugo: the failed check, its file and line, then exit 100 + its kind |
| `src/environment.yugo` | `memset` and `memcpy`, which the compiler calls for large copies; trap-free as well |

**The trap run:** `-append trap` reaches the kernel through semihosting's command line and
makes it index out of bounds. It prints `kotor trap: bounds at main.yugo:87` and exits 105.

**The checks:** the compiler checks everything the handlers run, through the GIC and timer
library calls, the spin lock's callback, the console's function table, integer formatting,
and `memcpy`. A trap or allocation anywhere on those paths is a build error (E0852, E0851).

**Testing:** the compiler's `[baremetal]` suite (tests/kotor_kernel.cpp) builds this project
and boots it at O0, at O2 and with `--branch-protection=pac-ret+bti`, normally and with
`-append trap`. A no-runtime project has no `@test`s of its own; the logic worth unit-testing
lives in the libraries (`arm64.Gic3` is tested over `mmio.Recorder`).

Runs on QEMU 8.1 (`virt-8.1`, pinned in `yugo.toml`). Skopjemu support is planned.
