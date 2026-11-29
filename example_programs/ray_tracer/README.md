# CPU path tracer

A standalone Yugo program that renders a clay sphere, a rough gold sphere, and a
glass sphere on neutral ground. It uses SIMD `f64` vectors, enum materials, bounded
iterative paths, and a fixed pinhole camera with a sky background.

## Run

With `yugoc` on your PATH, run these commands from this directory:

```sh
yugoc check
yugoc run --release
yugoc run --release -- --width 640 --height 360 --samples 128 --output showcase.ppm
```

In a compiler checkout, `../../build/release/yugoc` can replace `yugoc`.
The program writes a binary PPM (`P6`) image; open it with a PPM-capable image viewer
or convert it using your preferred image tool. No external assets or libraries are
required. Generated images and the local `build/` directory are ignored by Git.

```sh
yugoc run --release -- --help
```

| Option | Default | Accepted values |
| --- | --- | --- |
| `--width` | `320` | 1–4096 |
| `--height` | `180` | 1–4096 |
| `--samples` | `32` | 1–4096 samples per pixel |
| `--max-bounces` | `12` | 1–128 |
| `--seed` | `67` | Decimal `u64`, including zero |
| `--mode` | `parallel` | `sequential` or `parallel` |
| `--output` | `render.ppm` | Nonempty UTF-8 path without NUL bytes |
| `--help` | | Show usage without rendering |

Options take a separate value; repeated options use the last value. Output paths
are relative to the process working directory. An existing output file is replaced.
The destination is opened before rendering, so an invalid destination fails early;
a later render/write failure can leave an empty or partial file. Errors go to stderr
and return status 1. Successful renders return 0 and leave stdout empty.

## How it works

- `geometry.yugo`: ray/sphere intersections, closest-hit search, oriented normals,
  camera, and the fixed four-sphere scene.
- `materials.yugo`: cosine-weighted diffuse scattering, fuzzy metal reflection,
  and dielectric refraction with Schlick reflectance and total internal reflection.
- `sampling.yugo`: SplitMix64 with explicit wrapping arithmetic. The global seed,
  pixel index, and sample index determine a stream; workers never share an RNG.
- `render.yugo`: bounded path tracing, fixed-order sample accumulation, gamma-2
  encoding, and sequential/scoped-parallel dispatch into one RGB8 framebuffer.
- `image.yugo`: generic writer-based P6 encoding, buffering, and explicit flush.
- `cli.yugo`: validated arguments and environment/filesystem effects.

Parallel rendering uses `sync.parallel_for` to lend disjoint pixel spans to scoped
workers, using the available CPU parallelism. Both modes call the same pixel code,
with no allocation or synchronization in tracing. Identical settings produce the
same bytes regardless of chunking or worker scheduling. The framebuffer uses three
bytes per pixel; scene intersection is a linear scan of four spheres.

Paths that reach their bounce limit contribute black; increasing the limit reduces
this truncation bias. More samples reduce noise. The fixed intersection threshold
is suited to this scene's scale. No GPU, BVH, meshes, scene-file loader, depth of
field, or interactive window is implemented.

## Standalone tests

The colocated `.test.yugo` files belong only to this project:

```sh
yugoc test --interpret --profile=debug
yugoc test --interpret --profile=release
yugoc test --profile=debug -O0
yugoc test --profile=debug -O2
yugoc test --profile=release -O0
yugoc test --profile=release -O2
```

Tests cover geometric reference cases, material scattering, RNG reference words,
sample bounds, sequential/parallel parity with uneven chunks, repeated and
single-pixel renders, argument validation, exact PPM bytes, and short/failing writes.
The manifest gives each interpreted test 50 million steps and treats leaked owners
as failures. Native tests have a 60-second deadline and run with two test workers.

The interpreter is a correctness oracle for tiny images, rather than the intended
way to generate a showcase image. Give it an explicit step budget:

```sh
yugoc run --interpret --steps 50000000 -- --width 16 --height 9 --samples 2 --max-bounces 4 --mode sequential --output interpreted.ppm
yugoc run --release -- --width 16 --height 9 --samples 2 --max-bounces 4 --mode parallel --output native.ppm
cmp interpreted.ppm native.ppm
```

A frontend-only `yugoc` supports `check`, interpreted tests, and interpreted runs.
Native rendering requires a compiler built with LLVM. Validation results are
recorded in [the repository overview](../../docs/example-programs.md).
