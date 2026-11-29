-- nvim-dap integration: the `yugo` adapter runs `yugodbg --dap` (the interpreter
-- target with reverse stepping). Call setup() again after lazily loading nvim-dap.
local M = {}

function M.setup(options)
  options = options or require('yugo.config').options
  local ok, dap = pcall(require, 'dap')
  if not ok then
    return false
  end
  dap.adapters.yugo = {
    type = 'executable',
    command = options.debugger,
    args = vim.list_extend({ '--dap' }, require('yugo.config').include_args(options)),
  }
  dap.configurations.yugo = dap.configurations.yugo
    or {
      {
        type = 'yugo',
        request = 'launch',
        name = 'Debug file (interpreter)',
        program = '${file}',
        stopOnEntry = false,
        modulePaths = options.module_paths,
        packageRoots = options.package_roots,
      },
      {
        type = 'yugo',
        request = 'launch',
        name = 'Debug file, stop on entry',
        program = '${file}',
        stopOnEntry = true,
        modulePaths = options.module_paths,
        packageRoots = options.package_roots,
      },
    }
  return true
end

return M
