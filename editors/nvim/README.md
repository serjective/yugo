# yugo.nvim

Yugo language support for Neovim 0.11+: filetype, indentation, fallback syntax, the
`yugo-lsp` language server, `:Yugo*` commands, an nvim-dap adapter and
`:checkhealth yugo`. Installation and configuration: [docs/editors.md](../../docs/editors.md)
and `:help yugo`.

`tests/smoke.lua` is the headless end-to-end check run by `tests/nvim.cpp`.

## Project rewrites

Save the project and run `:YugoRewrite path/to/allocator.yugorewrite`.
Review the diff across local modules. Press `a` to recheck the preview and
apply edits to unsaved buffers, or `q` to cancel. Use `:ls` to see the
modified buffers. Set `rewrite = '/path/to/yugo-rewrite'` in `setup` if the
tool is outside your PATH. This works with LSP disabled.
