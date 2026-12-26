-- Run by the [rewrite][editors] Catch2 test in an isolated project.
if vim.fn.has('nvim-0.11') == 0 then
  io.write('YUGO-EDITOR-SKIP\n')
  return
end

local api = vim.api
local message = ''
vim.notify = function(value)
  message = value
end
require('yugo').setup({ lsp = false, dap = false, rewrite = _G.arg[1] })
vim.cmd('edit src/izmir.yugo')
local izmir = api.nvim_get_current_buf()
local function wait_for(predicate)
  assert(vim.wait(5000, predicate, 10), 'timed out: ' .. message)
end
local function press(key)
  vim.cmd('normal ' .. key)
end
local function preview()
  message = ''
  vim.cmd('YugoRewrite bursa.yugorewrite')
  wait_for(function() return vim.bo.filetype == 'diff' end)
  local diff = table.concat(api.nvim_buf_get_lines(0, 0, -1, false), '\n')
  assert(diff:find('src/tuna/van.yugo', 1, true) and diff:find('- 66\n+ 67', 1, true), diff)
end

preview()
press('q')
assert(not vim.bo[izmir].modified)
preview()
local rules = vim.fn.readfile('bursa.yugorewrite', 'b')
vim.fn.writefile({ 'rewrite { 66 } into { 68 }' }, 'bursa.yugorewrite')
press('a')
wait_for(function() return message:find('E0590') end)
assert(not vim.bo[izmir].modified)
press('q')
vim.fn.writefile(rules, 'bursa.yugorewrite', 'b')

preview()
press('a')
wait_for(function() return vim.bo[izmir].modified end)
local van = vim.fn.bufnr('src/tuna/van.yugo')
assert(van > 0 and vim.bo[van].modified)
assert(api.nvim_buf_get_lines(izmir, 0, 1, false)[1] == 'func main() -> Int { /* 🧿 */ return 67 + 67 - 67 }')
assert(api.nvim_buf_get_lines(van, 0, 1, false)[1] == 'public func ankara() -> Int { return 67 }')
vim.cmd('YugoRewrite bursa.yugorewrite')
assert(message:find('save '), message)
io.write('YUGO-EDITOR-OK\n')
