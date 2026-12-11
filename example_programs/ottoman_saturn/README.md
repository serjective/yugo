# Ottoman Saturn

An interactive gas giant with jade and copper cloud belts, ice rings, and a cratered moon.
Leave the camera at its starting position for 14 seconds to see the moon cross the planet.

![Ottoman Saturn at the start of the animation](preview.png)

## Run

On an Apple Silicon Mac with macOS 14 or later, Xcode Command Line Tools, and a
Yugo compiler with standalone Metal shader support, run this from the repository root.

```sh
./example_programs/ottoman_saturn/run.sh
```

Drag to orbit, scroll to zoom, and press **Space** to pause or resume. You can still move the
camera while paused. **R** restores the opening shot and restarts the clock. **Esc** or **Q** quits.

To save the moon's transit as a 1440×900 PNG without opening a window, supply a path and a
time in seconds. The default time is zero.

```sh
./example_programs/ottoman_saturn/run.sh --snapshot /tmp/ottoman_saturn-transit.png 14
```

Set `YUGOC` to select a compiler. The launcher otherwise uses `yugoc` on your path or a
native compiler build in this checkout. Generated Metal source, bindings and the viewer
executable go in `build/ottoman_saturn/`.

## Inside the frame

All three GPU stages live in [ottoman_saturn.yugo](ottoman_saturn.yugo).

- **Compute** runs once at startup. Each thread writes one half-float texel in a 1536×768
  cloud atlas. Periodic noise wraps around the equator, and two vortices twist the bands.
- **Vertex** emits one oversized triangle that covers the window.
- **Fragment** intersects a camera ray with the planet, ring plane and moon. It samples the
  cloud atlas with a latitude-dependent rotation speed, and uses the same ring density to
  draw the rings and cast their shadow onto the planet.

[viewer.mm](viewer.mm) dispatches the compute pass, copies its output into a filterable
Metal texture, handles input, and presents each frame. Windowed and PNG rendering use
the same Metal pipelines and generated Yugo bindings.
