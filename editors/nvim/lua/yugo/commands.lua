-- :Yugo* commands. Compiler invocations use vim.system with argument lists (no
-- shell), save the buffer first, and pass the configured module roots as -I.
local M = {}

local function options()
  return require('yugo.config').options
end

-- The workspace root of a buffer: its language server's root, else the root markers.
local function root_of(bufnr)
  local client = require('yugo.lsp').client(bufnr)
  if client and client.root_dir then
    return client.root_dir
  end
  return vim.fs.root(bufnr, options().root_markers) or vim.fn.getcwd()
end

function M.project_of(bufnr)
  local name = vim.api.nvim_buf_get_name(bufnr or 0)
  if name == '' then
    return nil
  end
  local root = vim.fs.root(name, { 'yugo.toml' })
  if not root then
    return nil
  end
  local relative = vim.fs.relpath and vim.fs.relpath(root, name) or name:sub(#root + 2)
  if relative and (vim.startswith(relative, 'src/') or vim.startswith(relative, 'tests/')) then
    return root
  end
  return nil
end

-- A project command in a terminal, from the project root.
local function project_terminal(root, arguments)
  local cmd = { options().compiler }
  vim.list_extend(cmd, arguments)
  vim.cmd('botright new')
  vim.fn.jobstart(cmd, { term = true, cwd = root })
  vim.cmd('startinsert')
end

-- :YugoBuild, :YugoFetch, :YugoUpdate: yugoc build|fetch|update in the buffer's project.
function M.project_command(name, arguments)
  local bufnr = vim.api.nvim_get_current_buf()
  local root = vim.fs.root(bufnr, { 'yugo.toml' })
  if not root then
    vim.notify('no yugo.toml above this buffer; create a project with `yugoc init`', vim.log.levels.WARN)
    return
  end
  if vim.bo[bufnr].modified and vim.bo[bufnr].buftype == '' then
    vim.cmd('silent update')
  end
  local cmd = { name }
  vim.list_extend(cmd, arguments or {})
  project_terminal(root, cmd)
end

local function include_args(bufnr)
  local args, root = {}, root_of(bufnr)
  local function add(flag, paths)
    for _, path in ipairs(paths) do
      path = vim.fs.normalize(path)
      if not vim.startswith(path, '/') then
        path = vim.fs.joinpath(root, path)
      end
      vim.list_extend(args, { flag, path })
    end
  end
  add('-I', options().module_paths)
  add('--package-root', options().package_roots)
  return args
end

-- The current buffer's file, written first; nil (with a message) for other buffers.
local function current_file()
  local bufnr = vim.api.nvim_get_current_buf()
  if vim.bo[bufnr].filetype ~= 'yugo' then
    vim.notify('not a Yugo buffer', vim.log.levels.WARN)
    return nil
  end
  local name = vim.api.nvim_buf_get_name(bufnr)
  if name == '' then
    vim.notify('save the buffer to a .yugo file first', vim.log.levels.WARN)
    return nil
  end
  if vim.bo[bufnr].modified then
    vim.cmd('silent update')
  end
  return name, bufnr
end

-- Quickfix items for decoded diagnostics (one-based scalar columns); `prefix` names a test.
local function diagnostic_items(diagnostics, prefix, items)
  items = items or {}
  local lines_of = {}
  for _, diagnostic in ipairs(diagnostics) do
    local range = diagnostic.range or {}
    local item = {
      text = string.format('[%s] %s%s', diagnostic.code or '', prefix and (prefix .. ': ') or '', diagnostic.message or ''),
      type = diagnostic.severity == 'error' and 'E' or (diagnostic.severity == 'warning' and 'W' or 'I'),
    }
    if type(range.file) == 'string' then
      item.filename = range.file
      item.lnum = range.line
      -- Convert the scalar column to Neovim's byte column.
      local lines = lines_of[range.file]
      if not lines and vim.fn.filereadable(range.file) == 1 then
        lines = vim.fn.readfile(range.file)
        lines_of[range.file] = lines
      end
      local line = lines and lines[range.line] or ''
      local ok_index, byte = pcall(vim.str_byteindex, line, 'utf-32', (range.column or 1) - 1, false)
      item.col = (ok_index and byte or (range.column or 1) - 1) + 1
    end
    table.insert(items, item)
    for _, note in ipairs(diagnostic.notes or {}) do
      table.insert(items, { text = 'note: ' .. note, type = 'I' })
    end
  end
  return items
end

-- Quickfix items from `yugoc --diagnostics=json` output.
function M.quickfix_items(document)
  local ok, decoded = pcall(vim.json.decode, document)
  if not ok or type(decoded) ~= 'table' or type(decoded.diagnostics) ~= 'table' then
    return nil
  end
  return diagnostic_items(decoded.diagnostics)
end

-- Failed tests as quickfix items, and the summary event, from `yugoc --test
-- --diagnostics=json` output (one JSON event per line); no summary when nothing ran.
function M.test_items(output)
  local items, summary = {}, nil
  for line in vim.gsplit(output or '', '\n', { plain = true, trimempty = true }) do
    local ok, event = pcall(vim.json.decode, line)
    if ok and type(event) == 'table' then
      if event.type == 'result' and event.outcome == 'failed' then
        local failure = type(event.failure) == 'table' and event.failure.diagnostics or {}
        diagnostic_items(failure, event.name, items)
      elseif event.type == 'summary' then
        summary = event
      end
    end
  end
  return items, summary
end

function M.check()
  local file, bufnr = current_file()
  if not file then
    return
  end
  local project = M.project_of(bufnr)
  local cmd = { options().compiler, '--check', '--diagnostics=json' }
  if project then
    cmd = { options().compiler, 'check', '--diagnostics=json' }
  else
    vim.list_extend(cmd, include_args(bufnr))
    table.insert(cmd, file)
  end
  vim.system(cmd, { text = true, cwd = project }, function(result)
    vim.schedule(function()
      local items = M.quickfix_items(result.stderr or '')
      if not items then
        vim.notify('yugoc failed: ' .. (result.stderr or ''), vim.log.levels.ERROR)
        return
      end
      vim.fn.setqflist({}, ' ', { title = 'yugoc --check', items = items })
      if #items == 0 then
        vim.notify('yugoc --check: no problems')
      else
        vim.cmd('copen')
      end
    end)
  end)
end

local function terminal(action)
  local file, bufnr = current_file()
  if not file then
    return
  end
  local cmd = { options().compiler, action }
  vim.list_extend(cmd, include_args(bufnr))
  table.insert(cmd, file)
  vim.cmd('botright new')
  vim.fn.jobstart(cmd, { term = true })
  vim.cmd('startinsert')
end

function M.run()
  local project = M.project_of(0)
  if project then
    if current_file() then
      project_terminal(project, { 'run' })
    end
    return
  end
  terminal('--run')
end

-- :YugoTest[!] [filter]: the file's tests (! in the interpreter), failures in quickfix.
function M.test(bang, filter)
  local file, bufnr = current_file()
  if not file then
    return
  end
  local project = M.project_of(bufnr)
  local cmd = { options().compiler, '--test', '--diagnostics=json' }
  if project then
    cmd = { options().compiler, 'test', '--diagnostics=json' }
  end
  if bang then
    table.insert(cmd, '--interpret')
  end
  if project then
    if filter and filter ~= '' then
      table.insert(cmd, filter)
    end
  else
    vim.list_extend(cmd, include_args(bufnr))
    if filter and filter ~= '' then
      vim.list_extend(cmd, { '--filter', filter })
    end
    table.insert(cmd, file)
  end
  vim.system(cmd, { text = true, cwd = project }, function(result)
    vim.schedule(function()
      local items, summary = M.test_items(result.stdout)
      if not summary then
        local compile = M.quickfix_items(result.stderr or '')
        if compile and #compile > 0 then
          vim.fn.setqflist({}, ' ', { title = 'yugoc --test', items = compile })
          vim.cmd('copen')
        else
          vim.notify('yugoc --test failed: ' .. (result.stderr or ''), vim.log.levels.ERROR)
        end
        return
      end
      vim.fn.setqflist({}, ' ', { title = 'yugoc --test', items = items })
      local message = string.format(
        'yugoc --test: %d passed, %d failed, %d skipped',
        summary.passed or 0,
        summary.failed or 0,
        summary.skipped or 0
      )
      if (summary.failed or 0) > 0 then
        vim.notify(message, vim.log.levels.WARN)
        vim.cmd('copen')
      else
        vim.notify(message)
      end
    end)
  end)
end

-- The `yugo.runTest` code lens: one test, exactly, in a terminal.
function M.run_test(test, bufnr)
  if type(test) ~= 'table' or type(test.name) ~= 'string' then
    vim.notify('yugo.runTest: missing test', vim.log.levels.ERROR)
    return
  end
  -- In a project: `yugoc test --exact NAME` from its root.
  if type(test.project) == 'string' then
    local arguments = { 'test', '--exact', test.name }
    if test.includeSkipped then
      table.insert(arguments, '--include-skipped')
    end
    project_terminal(test.project, arguments)
    return
  end
  local cmd = { options().compiler, '--test', '--exact', '--filter', test.name }
  if test.includeSkipped then
    table.insert(cmd, '--include-skipped')
  end
  if test.unit == 'module' and type(test.moduleName) == 'string' then
    vim.list_extend(cmd, { '--module-name', test.moduleName })
  end
  vim.list_extend(cmd, include_args(bufnr or 0))
  vim.list_extend(cmd, test.files or {})
  vim.cmd('botright new')
  vim.fn.jobstart(cmd, { term = true })
  vim.cmd('startinsert')
end

function M.interpret()
  terminal('--interpret')
end

-- Typed MIR of the current file in a scratch buffer; ! adds debug scopes/statements.
function M.mir(bang)
  local file, bufnr = current_file()
  if not file then
    return
  end
  local cmd = { options().compiler, bang and '--emit-mir=debug' or '--emit-mir' }
  vim.list_extend(cmd, include_args(bufnr))
  table.insert(cmd, file)
  vim.system(cmd, { text = true }, function(result)
    vim.schedule(function()
      if result.code ~= 0 then
        local items = M.quickfix_items(result.stderr or '')
        if items and #items > 0 then
          vim.fn.setqflist({}, ' ', { title = 'yugoc --emit-mir', items = items })
          vim.cmd('copen')
        else
          vim.notify('yugoc --emit-mir failed: ' .. (result.stderr or ''), vim.log.levels.ERROR)
        end
        return
      end
      vim.cmd('botright new')
      local scratch = vim.api.nvim_get_current_buf()
      vim.bo[scratch].buftype = 'nofile'
      vim.bo[scratch].bufhidden = 'wipe'
      vim.bo[scratch].swapfile = false
      vim.api.nvim_buf_set_lines(scratch, 0, -1, false, vim.split(result.stdout or '', '\n', { trimempty = true }))
      vim.bo[scratch].modifiable = false
      pcall(vim.api.nvim_buf_set_name, scratch, 'yugo-mir://' .. vim.fn.fnamemodify(file, ':t'))
    end)
  end)
end

function M.info()
  local client = require('yugo.lsp').client(0)
  if not client then
    vim.notify('yugo-lsp is not attached to this buffer', vim.log.levels.WARN)
    return
  end
  local params = { textDocument = vim.lsp.util.make_text_document_params(0) }
  client:request('yugo/unitInfo', params, function(err, result)
    if err then
      vim.notify('yugo/unitInfo: ' .. (err.message or vim.inspect(err)), vim.log.levels.ERROR)
      return
    end
    local lines = {
      string.format('unit: %s %s', result.unit.kind, result.unit.name),
      string.format('files: %d root, %d loaded', #result.files, result.loaded),
      string.format('diagnostics: %d, analysis %.1f ms (generation %d)', result.diagnostics, result.milliseconds, result.generation),
    }
    for _, timing in ipairs(result.timings or {}) do
      table.insert(lines, string.format('  %-18s %8.2f ms', timing.phase, timing.milliseconds))
    end
    vim.notify(table.concat(lines, '\n'))
  end, 0)
end

function M.log()
  local path = options().log_file or vim.lsp.get_log_path()
  vim.cmd('botright split ' .. vim.fn.fnameescape(vim.fs.normalize(path)))
end

function M.format()
  local client = require('yugo.lsp').client(0)
  if not client then
    vim.notify('yugo-lsp is not attached to this buffer', vim.log.levels.WARN)
    return
  end
  vim.lsp.buf.format({ bufnr = 0, id = client.id, timeout_ms = 2000 })
end

local registered = false
function M.register()
  if registered then
    return
  end
  registered = true
  local command = vim.api.nvim_create_user_command
  command('YugoCheck', M.check, { desc = 'Check the current file with yugoc into the quickfix list' })
  command('YugoRun', M.run, { desc = 'Compile and run the current file in a terminal' })
  command('YugoInterpret', M.interpret, { desc = 'Run the current file in the MIR interpreter' })
  command('YugoTest', function(args)
    M.test(args.bang, args.args)
  end, { bang = true, nargs = '?', desc = "Run the file's tests (! in the interpreter) into quickfix" })
  command('YugoMir', function(args)
    M.mir(args.bang)
  end, { bang = true, desc = 'Show typed MIR (! adds debug scopes)' })
  command('YugoRestart', function()
    require('yugo.lsp').restart()
  end, { desc = 'Restart yugo-lsp' })
  command('YugoInfo', M.info, { desc = 'Show how yugo-lsp analyzes the current buffer' })
  command('YugoLog', M.log, { desc = 'Open the yugo-lsp log' })
  command('YugoFormat', M.format, { desc = 'Format the current buffer with yugo-lsp' })
  command('YugoRewrite', function(args)
    require('yugo.rewrite').review(options().rewrite, args.fargs[1])
  end, { nargs = 1, complete = 'file', desc = 'Review a rule file against the saved Yugo project' })
  command('YugoBuild', function(args)
    M.project_command('build', args.bang and { '--release' } or {})
  end, { bang = true, desc = "Build the buffer's project (! for release)" })
  command('YugoFetch', function()
    M.project_command('fetch')
  end, { desc = "Fetch the dependencies of the buffer's project" })
  command('YugoUpdate', function(args)
    M.project_command('update', args.fargs)
  end, { nargs = '*', desc = "Update the project's dependencies (yugoc update [NAME...])" })
end

return M
