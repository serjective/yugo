-- :checkhealth yugo
local M = {}

local function executable(name, description)
  if vim.fn.executable(name) == 1 then
    local result = vim.system({ name, '--version' }, { text = true }):wait(5000)
    local version = vim.trim((result.stdout or '') .. (result.stderr or ''))
    vim.health.ok(string.format('%s: %s (%s)', description, vim.fn.exepath(name), version ~= '' and version or 'no version'))
    return true
  end
  vim.health.error(string.format('%s: `%s` is not executable', description, name), {
    'Build the compiler (cmake --build --preset release) and put build/release on PATH,',
    'or set the path in require("yugo").setup({ ... }).',
  })
  return false
end

function M.check()
  local options = require('yugo.config').options
  vim.health.start('yugo.nvim')
  if vim.fn.has('nvim-0.11') == 1 then
    vim.health.ok('Neovim ' .. tostring(vim.version()))
  else
    vim.health.error('Neovim 0.11 or newer is required')
  end
  vim.health.start('Executables')
  executable(options.cmd[1], 'language server')
  executable(options.compiler, 'compiler')
  executable(options.debugger, 'debugger')
  vim.health.start('Packages')
  for _, tool in ipairs({ { 'git', 'git dependencies' }, { 'curl', 'archive dependencies' } }) do
    if vim.fn.executable(tool[1]) == 1 then
      vim.health.ok(string.format('%s: %s', tool[2], vim.fn.exepath(tool[1])))
    else
      vim.health.warn(string.format('%s need `%s`, which is not executable', tool[2], tool[1]))
    end
  end
  vim.health.start('Configuration')
  for _, entry in ipairs({ { options.module_paths, 'module path' }, { options.package_roots, 'package root' } }) do
    for _, path in ipairs(entry[1]) do
      if vim.fn.isdirectory(vim.fs.normalize(path)) == 1 or not vim.startswith(vim.fs.normalize(path), '/') then
        vim.health.ok(entry[2] .. ': ' .. path)
      else
        vim.health.warn(entry[2] .. ' is not a directory: ' .. path)
      end
    end
  end
  if vim.lsp.is_enabled and vim.lsp.is_enabled('yugo') then
    vim.health.ok('the yugo language server is enabled')
  elseif options.lsp then
    vim.health.warn('the yugo language server is not enabled; call require("yugo").setup()')
  end
  local clients = vim.lsp.get_clients({ name = 'yugo' })
  vim.health.info(string.format('%d running yugo-lsp client(s)', #clients))
  vim.health.start('Debugging')
  if pcall(require, 'dap') then
    if require('dap').adapters.yugo then
      vim.health.ok('nvim-dap adapter `yugo` is registered')
    else
      vim.health.warn('nvim-dap is installed but the `yugo` adapter is not registered', {
        'Call require("yugo.dap").setup() after loading nvim-dap.',
      })
    end
  else
    vim.health.info('nvim-dap is not installed; debugging uses yugodbg directly')
  end
end

return M
