-- Language server wiring through vim.lsp.config / vim.lsp.enable (Neovim 0.11).
local M = {}

M.name = 'yugo'

-- yugo-lsp settings: the plugin's module paths and package roots plus any other `settings`.
function M.server_settings(options)
  local settings = vim.deepcopy(options.settings)
  settings.modulePaths = settings.modulePaths or options.module_paths
  settings.packageRoots = settings.packageRoots or options.package_roots
  return settings
end

-- Neovim does not show relatedInformation; the float adds it after the message.
local function format(diagnostic)
  local message = diagnostic.message
  local lsp = diagnostic.user_data and diagnostic.user_data.lsp or {}
  for _, related in ipairs(lsp.relatedInformation or {}) do
    local location = related.location or {}
    local path = location.uri and vim.uri_to_fname(location.uri) or '?'
    local start = location.range and location.range.start or { line = 0, character = 0 }
    message = message
      .. string.format(
        '\n%s:%d:%d: %s',
        vim.fn.fnamemodify(path, ':~:.'),
        start.line + 1,
        start.character + 1,
        related.message or ''
      )
  end
  return message
end

function M.setup(options)
  local cmd = vim.deepcopy(options.cmd)
  if options.log_file then
    vim.list_extend(cmd, { '--log', vim.fs.normalize(options.log_file) })
  end
  local settings = M.server_settings(options)
  local markers = options.root_markers
  vim.lsp.config(M.name, {
    cmd = cmd,
    -- yugo.toml and yugo.lock get manifest diagnostics; other TOML files are left alone.
    filetypes = { 'yugo', 'toml' },
    root_markers = markers,
    root_dir = function(bufnr, on_dir)
      local name = vim.fs.basename(vim.api.nvim_buf_get_name(bufnr))
      if vim.bo[bufnr].filetype == 'toml' and name ~= 'yugo.toml' and name ~= 'yugo.lock' then
        return
      end
      on_dir(vim.fs.root(bufnr, markers) or vim.fn.getcwd())
    end,
    init_options = settings,
    settings = { yugo = settings },
  })
  local group = vim.api.nvim_create_augroup('yugo.lsp', { clear = true })
  vim.api.nvim_create_autocmd('LspAttach', {
    group = group,
    callback = function(event)
      local client = vim.lsp.get_client_by_id(event.data.client_id)
      if not client or client.name ~= M.name then
        return
      end
      vim.diagnostic.config({ float = { format = format } }, vim.lsp.diagnostic.get_namespace(client.id))
      -- Contextual words used as keywords have no dedicated highlight group.
      vim.api.nvim_set_hl(0, '@lsp.mod.mutable.yugo', { default = true, underline = true })
      if options.codelens and client:supports_method('textDocument/codeLens') then
        vim.lsp.codelens.refresh({ bufnr = event.buf })
        vim.api.nvim_create_autocmd({ 'BufEnter', 'InsertLeave', 'BufWritePost' }, {
          group = group,
          buffer = event.buf,
          callback = function()
            vim.lsp.codelens.refresh({ bufnr = event.buf })
          end,
        })
      end
      if options.format_on_save and client:supports_method('textDocument/formatting') then
        vim.api.nvim_create_autocmd('BufWritePre', {
          group = group,
          buffer = event.buf,
          callback = function()
            vim.lsp.buf.format({ bufnr = event.buf, id = client.id, timeout_ms = 2000 })
          end,
        })
      end
    end,
  })
  -- The server's lenses name this command; the plugin runs it (the server never runs
  -- programs).
  vim.lsp.commands['yugo.runTest'] = function(command, context)
    require('yugo.commands').run_test((command.arguments or {})[1], context and context.bufnr)
  end
  vim.lsp.enable(M.name)
end

-- The yugo client attached to a buffer, if any.
function M.client(bufnr)
  return vim.lsp.get_clients({ bufnr = bufnr or 0, name = M.name })[1]
end

-- Stops every yugo client and starts fresh ones for the yugo buffers.
function M.restart()
  local buffers = {}
  local clients = vim.lsp.get_clients({ name = M.name })
  for _, client in ipairs(clients) do
    for bufnr in pairs(client.attached_buffers) do
      buffers[bufnr] = true
    end
    client:stop()
  end
  for _, bufnr in ipairs(vim.api.nvim_list_bufs()) do
    if vim.api.nvim_buf_is_loaded(bufnr) and vim.bo[bufnr].filetype == 'yugo' then
      buffers[bufnr] = true
    end
  end
  vim.wait(3000, function()
    for _, client in ipairs(clients) do
      if not client:is_stopped() then
        return false
      end
    end
    return true
  end, 20)
  for bufnr in pairs(buffers) do
    if vim.api.nvim_buf_is_valid(bufnr) and vim.bo[bufnr].buftype == '' then
      local config = vim.deepcopy(vim.lsp.config[M.name])
      config.root_dir = config.root_dir or vim.fs.root(bufnr, config.root_markers or { '.git' })
      vim.lsp.start(config, { bufnr = bufnr })
    end
  end
end

return M
