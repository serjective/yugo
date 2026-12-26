-- Plugin options (see :help yugo-configuration).
local M = {}

M.defaults = {
  -- The language server command; a list, or a string for one executable.
  cmd = { 'yugo-lsp' },
  -- Compiler and debugger used by :YugoCheck/:YugoRun/:YugoMir and nvim-dap.
  compiler = 'yugoc',
  rewrite = 'yugo-rewrite',
  debugger = 'yugodbg',
  -- Module roots (-I) for the server, the commands and the debugger. Relative
  -- entries resolve against the workspace root.
  module_paths = {},
  -- Package roots (--package-root) for embedded files: a file under one of them may
  -- embed any file under it. Relative entries resolve against the workspace root.
  package_roots = {},
  -- Further yugo-lsp settings: maxErrors, diagnosticsDelay, check, docsBase,
  -- codeLens, enabledWarnings (for example { 'copy-at-last-use' }).
  settings = {},
  -- A project's yugo.toml decides the root before a repository's .git.
  root_markers = { 'yugo.toml', '.git' },
  -- Start the language server for yugo buffers.
  lsp = true,
  -- Register the `yugo` nvim-dap adapter when nvim-dap is installed.
  dap = true,
  -- Append yugo-lsp log lines to this file (passed as --log).
  log_file = nil,
  -- Format on write (language server formatting; see :help yugo-format).
  format_on_save = false,
  -- "Run test" code lenses above @test functions (see :help yugo-codelens).
  codelens = true,
}

M.options = vim.deepcopy(M.defaults)

function M.apply(opts)
  opts = opts or {}
  vim.validate('opts', opts, 'table')
  local merged = vim.tbl_deep_extend('force', vim.deepcopy(M.defaults), opts)
  if type(merged.cmd) == 'string' then
    merged.cmd = { merged.cmd }
  end
  vim.validate('cmd', merged.cmd, 'table')
  vim.validate('compiler', merged.compiler, 'string')
  vim.validate('rewrite', merged.rewrite, 'string')
  vim.validate('debugger', merged.debugger, 'string')
  vim.validate('module_paths', merged.module_paths, 'table')
  vim.validate('package_roots', merged.package_roots, 'table')
  vim.validate('settings', merged.settings, 'table')
  vim.validate('codelens', merged.codelens, 'boolean')
  vim.validate('root_markers', merged.root_markers, 'table')
  vim.validate('lsp', merged.lsp, 'boolean')
  vim.validate('dap', merged.dap, 'boolean')
  vim.validate('log_file', merged.log_file, 'string', true)
  vim.validate('format_on_save', merged.format_on_save, 'boolean')
  M.options = merged
  return merged
end

-- -I and --package-root arguments for the compiler and debugger.
function M.include_args(options)
  local args = {}
  options = options or M.options
  for _, path in ipairs(options.module_paths) do
    table.insert(args, '-I')
    table.insert(args, vim.fs.normalize(path))
  end
  for _, path in ipairs(options.package_roots) do
    table.insert(args, '--package-root')
    table.insert(args, vim.fs.normalize(path))
  end
  return args
end

return M
