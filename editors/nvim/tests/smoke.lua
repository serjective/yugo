-- Headless end-to-end check of yugo.nvim against the built tools (tests/nvim.cpp).
-- Arguments: <yugo-lsp> <yugoc> <yugodbg> <scratch directory>. Prints YUGO-NVIM-OK
-- and exits 0 on success; exits 1 with a message on the first failure.
local lsp_path, compiler, debugger, scratch = unpack(_G.arg)
local failures = 0

local function fail(message)
  io.stderr:write('FAILED: ' .. message .. '\n')
  failures = failures + 1
end
local function check(condition, message)
  if not condition then
    fail(message)
  end
  return condition
end
local function wait(milliseconds, predicate, what)
  if not vim.wait(milliseconds, predicate, 20) then
    fail('timed out waiting for ' .. what)
    return false
  end
  return true
end
local function write(path, text)
  local file = assert(io.open(path, 'w'))
  file:write(text)
  file:close()
end

local notified = {}
vim.notify = function(message)
  table.insert(notified, message)
end

require('yugo').setup({
  cmd = { lsp_path },
  compiler = compiler,
  debugger = debugger,
  settings = { diagnosticsDelay = 0 },
  root_markers = { '.yugo-root' },
})
write(scratch .. '/.yugo-root', '')

-- Filetype, ftplugin, syntax.
local sarajevo = scratch .. '/sarajevo.yugo'
write(sarajevo, 'func main() {\n    let x: Int = true\n    print(x)\n}\n')
vim.cmd('edit ' .. vim.fn.fnameescape(sarajevo))
check(vim.bo.filetype == 'yugo', 'filetype is ' .. vim.bo.filetype)
check(vim.bo.shiftwidth == 4 and vim.bo.expandtab, 'ftplugin indentation')
check(vim.bo.commentstring == '// %s', 'commentstring is ' .. vim.bo.commentstring)
check(vim.b.current_syntax == 'yugo', 'syntax/yugo.vim is loaded')
local group = vim.fn.synIDattr(vim.fn.synID(1, 1, 1), 'name')
check(group == 'yugoKeyword', '`func` highlights as yugoKeyword, got ' .. group)

-- The language server attaches and publishes diagnostics.
wait(20000, function()
  return require('yugo.lsp').client(0) ~= nil
end, 'yugo-lsp to attach')
local client = require('yugo.lsp').client(0)
if client then
  check(client.offset_encoding == 'utf-8', 'negotiated ' .. tostring(client.offset_encoding))
  check(client.root_dir == vim.fs.normalize(vim.uv.fs_realpath(scratch)) or client.root_dir == scratch,
    'root dir ' .. tostring(client.root_dir))
end
wait(20000, function()
  return #vim.diagnostic.get(0) > 0
end, 'diagnostics')
local diagnostics = vim.diagnostic.get(0)
if check(#diagnostics == 1, #diagnostics .. ' diagnostics') then
  check(diagnostics[1].code == 'E0203', 'code ' .. tostring(diagnostics[1].code))
  check(diagnostics[1].lnum == 1 and diagnostics[1].col == 17, 'position ' .. diagnostics[1].lnum .. ':' .. diagnostics[1].col)
end

-- :YugoInfo reports the unit.
notified = {}
vim.cmd('YugoInfo')
wait(10000, function()
  return #notified > 0
end, ':YugoInfo')
check(notified[1] and notified[1]:find('unit: program', 1, true), ':YugoInfo output ' .. tostring(notified[1]))

-- :YugoCheck fills the quickfix list from the compiler's JSON diagnostics.
vim.cmd('YugoCheck')
wait(20000, function()
  return #vim.fn.getqflist() > 0
end, ':YugoCheck quickfix items')
local items = vim.fn.getqflist()
if check(#items >= 1, 'quickfix items') then
  check(items[1].lnum == 2 and items[1].col == 18, 'quickfix position ' .. items[1].lnum .. ':' .. items[1].col)
  check(items[1].text:find('E0203', 1, true), 'quickfix text ' .. items[1].text)
end
vim.cmd('cclose')

-- Fixing the buffer clears the diagnostics without saving.
vim.api.nvim_buf_set_lines(0, 1, 2, false, { '    let x: Int = 67' })
wait(20000, function()
  return #vim.diagnostic.get(0) == 0
end, 'diagnostics to clear')

-- Language features through Neovim's client.
vim.api.nvim_buf_set_lines(0, 0, -1, false, {
  'struct Most { let span: Int }',
  'func main() {',
  '    let most = Most(span: 67)',
  '    print(most.span)',
  '}',
})
local function request(method, params)
  local now = require('yugo.lsp').client(0)
  if not now then
    return nil
  end
  local response = now:request_sync(method, params, 10000, 0)
  return response and response.result
end
local function at(line, character)
  return { textDocument = vim.lsp.util.make_text_document_params(0), position = { line = line, character = character } }
end
-- Neovim sends the change asynchronously; requests before the server analyzed it fail
-- with ContentModified, so wait until the new text answers.
local hover
wait(20000, function()
  hover = request('textDocument/hover', at(3, 11))
  return hover ~= nil
end, 'hover on the edited buffer')
check(hover and hover.contents.value:find('let most: Most', 1, true), 'hover on most: ' .. vim.inspect(hover))
local definition = request('textDocument/definition', at(3, 16))
check(definition and definition.range.start.line == 0, 'definition of span: ' .. vim.inspect(definition))
local completion = request('textDocument/completion', at(3, 15))
local labels = {}
for _, item in ipairs(completion and completion.items or {}) do
  labels[item.label] = true
end
check(labels.span, 'completion after most.: ' .. vim.inspect(vim.tbl_keys(labels)))
local rename = request('textDocument/rename', vim.tbl_extend('force', at(2, 9), { newName = 'bridge' }))
check(rename and rename.changes, 'rename edit: ' .. vim.inspect(rename))
wait(20000, function()
  local found = vim.lsp.semantic_tokens.get_at_pos(0, 0, 8) or {}
  return found[1] ~= nil and found[1].type == 'struct'
end, 'semantic token highlights')
local tokens = vim.lsp.semantic_tokens.get_at_pos(0, 0, 8) or {}
check(tokens[1] and tokens[1].type == 'struct', 'semantic token for Most: ' .. vim.inspect(tokens))

-- :YugoFormat formats the buffer through the server.
vim.api.nvim_buf_set_lines(0, 0, -1, false, { 'func main() {', 'let x=67', '', '', '    print(x)', '}' })
vim.cmd('YugoFormat')
local formatted = vim.api.nvim_buf_get_lines(0, 0, -1, false)
check(vim.deep_equal(formatted, { 'func main() {', '    let x = 67', '', '    print(x)', '}' }),
  ':YugoFormat result: ' .. vim.inspect(formatted))

-- :YugoMir shows typed MIR in a scratch buffer (this saves the buffer first).
local source = vim.api.nvim_get_current_buf()
vim.cmd('YugoMir')
wait(20000, function()
  return vim.api.nvim_get_current_buf() ~= source
end, ':YugoMir buffer')
local mir = table.concat(vim.api.nvim_buf_get_lines(0, 0, -1, false), '\n')
check(mir:find('Main.main', 1, true) ~= nil, ':YugoMir shows Main.main')
check(vim.bo.buftype == 'nofile', ':YugoMir buffer is scratch')
vim.cmd('close')

-- :YugoTest! runs the file's tests in the interpreter; failures land in quickfix.
local testovi = scratch .. '/testovi.yugo'
write(testovi, '@test func sabira() { assert(60 + 7 == 67) }\n@test func pada() { assert(60 + 6 == 67) }\n')
vim.cmd('edit ' .. vim.fn.fnameescape(testovi))
check(vim.lsp.commands['yugo.runTest'] ~= nil, 'the yugo.runTest lens command is registered')
vim.fn.setqflist({}, ' ', { items = {} })
vim.cmd('YugoTest!')
wait(30000, function()
  return #vim.fn.getqflist() > 0
end, ':YugoTest! quickfix items')
local failed = vim.fn.getqflist()
if check(#failed >= 1, ':YugoTest! failures') then
  check(failed[1].lnum == 2 and failed[1].col == 21, ':YugoTest! position ' .. failed[1].lnum .. ':' .. failed[1].col)
  check(failed[1].text:find('[R0001] Main.pada: assertion failed', 1, true), ':YugoTest! text ' .. failed[1].text)
end
vim.cmd('cclose')
wait(20000, function()
  return #vim.lsp.codelens.get(0) == 2
end, 'two Run test code lenses')

-- A project: files under yugo.toml are analyzed as the package, its lenses run
-- `yugoc test` in the project, and yugo.toml (but no other TOML file) gets diagnostics.
check(require('yugo.config').defaults.root_markers[1] == 'yugo.toml', 'yugo.toml is the first root marker')

-- package_roots reach the server settings and the compiler and debugger arguments.
local roots = { module_paths = { 'src' }, package_roots = { 'assets' }, settings = {} }
check(vim.deep_equal(require('yugo.lsp').server_settings(roots).packageRoots, { 'assets' }),
  'packageRoots setting')
check(vim.deep_equal(require('yugo.config').include_args(roots), { '-I', 'src', '--package-root', 'assets' }),
  'include_args passes --package-root')
local project = scratch .. '/edirne'
vim.fn.mkdir(project .. '/src', 'p')
write(project .. '/yugo.toml', '[package]\nname = "edirne"\nversion = "0.1.0"\n')
write(project .. '/src/main.yugo', 'func main() {}\n')
write(project .. '/src/main.test.yugo', '@test func calisir() { assert(60 + 7 == 67) }\n')
vim.cmd('edit ' .. vim.fn.fnameescape(project .. '/src/main.test.yugo'))
local real_project = vim.uv.fs_realpath(project)
check(vim.uv.fs_realpath(require('yugo.commands').project_of(0) or '') == real_project, 'project_of finds the project')
wait(20000, function()
  return #vim.lsp.codelens.get(0) == 1
end, 'a project Run test lens')
local lens = vim.lsp.codelens.get(0)[1]
if check(lens and lens.command, 'the project lens has a command') then
  local argument = lens.command.arguments[1]
  check(argument.unit == 'project', 'the lens unit is ' .. tostring(argument.unit))
  check(vim.uv.fs_realpath(argument.project or '') == real_project, 'the lens names the project')
end
write(project .. '/yugo.toml', '[package]\nname = "edirne"\nversion = "0.1.0"\nlisence = "MIT"\n')
vim.cmd('edit ' .. vim.fn.fnameescape(project .. '/yugo.toml'))
check(vim.bo.filetype == 'toml', 'yugo.toml keeps the toml filetype')
wait(20000, function()
  return #vim.diagnostic.get(0) == 1
end, 'yugo.toml diagnostics')
local manifest_diagnostic = vim.diagnostic.get(0)[1]
check(manifest_diagnostic and manifest_diagnostic.code == 'E0510', 'yugo.toml reports E0510')
write(scratch .. '/Kotor.toml', 'x = 1\n')
vim.cmd('edit ' .. vim.fn.fnameescape(scratch .. '/Kotor.toml'))
vim.wait(300)
check(require('yugo.lsp').client(0) == nil, 'other TOML files get no yugo client')
check(vim.fn.exists(':YugoBuild') == 2 and vim.fn.exists(':YugoFetch') == 2 and vim.fn.exists(':YugoUpdate') == 2, 'project commands exist')
vim.cmd('edit ' .. vim.fn.fnameescape(testovi))

-- :checkhealth yugo finds the executables.
vim.cmd('checkhealth yugo')
local report = table.concat(vim.api.nvim_buf_get_lines(0, 0, -1, false), '\n')
check(report:find('language server', 1, true) ~= nil, 'health report mentions the server')
check(report:find('ERROR', 1, true) == nil, 'health report has errors:\n' .. report)

-- :YugoRestart brings a new client up.
vim.cmd('tabclose')
local previous = client and client.id
vim.cmd('YugoRestart')
wait(20000, function()
  local now = require('yugo.lsp').client(0)
  return now ~= nil and now.id ~= previous
end, 'a restarted client')

if failures == 0 then
  io.stdout:write('YUGO-NVIM-OK\n')
end
for _, c in ipairs(vim.lsp.get_clients()) do
  c:stop(true)
end
vim.cmd(failures == 0 and 'qa!' or 'cquit 1')
