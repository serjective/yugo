-- Buffer settings for Yugo sources: four-space indentation, // comments.
if vim.b.did_ftplugin then
  return
end
vim.b.did_ftplugin = 1

vim.bo.commentstring = '// %s'
vim.bo.comments = 's1:/*,mb:*,ex:*/,://'
vim.bo.shiftwidth = 4
vim.bo.tabstop = 4
vim.bo.softtabstop = 4
vim.bo.expandtab = true
vim.bo.suffixesadd = '.yugo'
-- Wrap comments at textwidth and continue them on new lines, never code.
vim.opt_local.formatoptions:remove('t')
vim.opt_local.formatoptions:append('croql')

vim.b.undo_ftplugin = table.concat({
  'setlocal commentstring< comments< shiftwidth< tabstop< softtabstop< expandtab<',
  'setlocal suffixesadd< formatoptions<',
}, ' | ')
