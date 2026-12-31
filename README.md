

<img src="./assets/yugolang.png" width="256px"/>

#### Zdravo! Përshëndetje! Bună! Hoş geldiniz (خوش گلديكز)!

Yugo is a programming language empowering humans and agents to create working, performant, and reliable software, enabling them to solve their most important problems. Its features include (or will include):

- **Understandable syntax**: easy for humans and agents.
- **Multimodal memory management**: automatic reference counting, check borrowing, heap-free memory regions, and manual memory management: giving you complete control over how data is managed without the need to memorize complex lifetime rules.
- An **typed effects** system, replacing the need for exceptions and allowing one to quarantine dependencies.
- Easy **cross-compilation** and static builds.
- First-class **formal verification** for correct code. Z3, Lean and HOL4 backends are provided.
- Focus on **human ergonomics**. I handwrite Yugo code and LSP/neovim plugins are provided.
- **Performance programming features**: a tile library, CPU intrinsics, and inline ASM that flows with the rest of the language is provided.
- **Fast at compile and runtime**: One Yugo program compiles **3.5–5x faster** than a Rust counterpart while achieving **8–12x more compute efficiency** during compilation, while being faster at runtime.

The most significant Yugo projects are currently under The Ottoman Project, a GPU and parallel compute initiative for Yugo. Ottoman software includes (but is not limited to):

* Tezhip and Rumi: Vulkan/Direct3D/OpenGL graphics API translation layer and a shader compiler. **Vulkan 1.0-1.4, Direct3D 8-12, and OpenGL** frontends are implemented. 
* OttoFont: Font Rendering Infrastructure that outperforms established libraries on Ottoman Turkish (obviously :), Serbian Cyrillic, Hindi, and Chinese.	
* BulgaWatch: Video/Audio Player and Infrastructure. It includes decoders/kernels/scalers for the most important multimedia workflows which are slightly behind, match, or **exceed performance** of established multimedia libraries. 
* Limba: An AI/ML **training and alignment library**, with first class support for studying new architectures like looped transformers and AI alignment techniques like mechanistic interperability and sparse autoencoders.

Yugo is also used for the Skopjemu emulator. Skopjemu supports ARM64, x64, and PowerPC guests and the device models are increasingly being proven with the help of the HOL4 backend.


[Install/Build Yugo](docs_public/building.md)

[Yugo Language Reference](https://serjective.org/yugo/yugo-reference.html)

[Discord](https://discord.gg/EqcNMcyFx)

## Greatest Hits
* [Skopjemu](https://serjective.org/skopjemu): a ARM64, PowerPC, and x86-64 emulator/hypervisor written in Yugo.
* [The Ottoman Project](https://serjective.org/ottoman): Parallel Compute Infrastructure in Yugo. 