# Yugo for Visual Studio Code

Syntax highlighting and debugging for Yugo.

- **`yugo` debugger** — runs `yugodbg --dap` over the MIR interpreter: breakpoints
  (conditions, hit counts, logpoints), function breakpoints, stepping, ownership-aware
  variables (ARC counts, borrow state, moved values), trap stops and *reverse
  execution* (Step Back, Reverse Continue). Runs are deterministic (`seed`). With
  `"system": "host"` or `"virtual"` programs perform real or in-memory I/O, which
  reverse execution replays instead of repeating; `"replay"` debugs a `.yrec`
  interpreter recording.
- **Native debugging** — the "Yugo: native binary with lldb-dap" snippet launches a
  `yugoc -g` executable under the LLVM `lldb-dap` extension with the Yugo LLDB
  formatters (`tools/lldb/yugo.py`) and trap breakpoints.

Set `yugo.debugger.path` if `yugodbg` is not on your `PATH`. See
[docs/debugging.md](../../docs/debugging.md) for the full debugger reference.

## Project rewrites

Save the project, open a project file and run **Yugo: Rewrite Project**
from the Command Palette in a trusted workspace. Choose a rule file and
review each change in the **Yugo Rewrite** output. **Apply Edits** rechecks
the preview and submits a single workspace edit. Review the modified
buffers before saving them. Dismiss the prompt or choose **Cancel** to
leave the files alone.

Set `yugo.rewrite.path` if `yugo-rewrite` is outside your PATH.
