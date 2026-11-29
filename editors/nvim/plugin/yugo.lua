-- Registers the :Yugo* commands; the language server starts through setup() or
-- vim.lsp.enable('yugo').
if vim.g.loaded_yugo then
  return
end
vim.g.loaded_yugo = 1

if vim.fn.has('nvim-0.11') == 0 then
  vim.notify_once('yugo.nvim requires Neovim 0.11 or newer', vim.log.levels.WARN)
  return
end

require('yugo.commands').register()
