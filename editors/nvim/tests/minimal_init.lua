-- Minimal init for headless tests: only this plugin on the runtimepath.
-- Usage: nvim --headless --clean -u tests/minimal_init.lua -l tests/smoke.lua ...
local plugin = vim.fs.dirname(vim.fs.dirname(vim.fs.normalize(debug.getinfo(1, 'S').source:sub(2))))
vim.opt.runtimepath:prepend(plugin)
vim.opt.swapfile = false
vim.cmd('filetype plugin indent on')
vim.cmd('syntax on')
vim.cmd('runtime! ftdetect/yugo.lua')
vim.cmd('runtime! plugin/yugo.lua')
