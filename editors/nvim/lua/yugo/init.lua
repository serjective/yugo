-- yugo.nvim: Yugo language support for Neovim 0.11+ (see :help yugo).
local M = {}

function M.setup(opts)
  if vim.fn.has('nvim-0.11') == 0 then
    vim.notify('yugo.nvim requires Neovim 0.11 or newer', vim.log.levels.ERROR)
    return
  end
  local options = require('yugo.config').apply(opts)
  -- Plugin managers that load this directory lazily may miss ftdetect/.
  vim.filetype.add({ extension = { yugo = 'yugo' } })
  require('yugo.commands').register()
  if options.lsp then
    require('yugo.lsp').setup(options)
  end
  if options.dap then
    require('yugo.dap').setup(options)
  end
end

return M
