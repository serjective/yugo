-- Default yugo-lsp configuration for vim.lsp.enable('yugo') (Neovim 0.11+).
-- require('yugo').setup() layers the plugin options on top with vim.lsp.config().
return {
  cmd = { 'yugo-lsp' },
  filetypes = { 'yugo' },
  root_markers = { 'yugo.toml', '.git' },
}
