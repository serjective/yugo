" Vim indent file
" Language: Yugo
" Braces delimit blocks; statements end at newlines. C indentation fits, without
" treating # (directives) as preprocessor lines or requiring semicolons.
if exists('b:did_indent')
  finish
endif
let b:did_indent = 1

setlocal cindent
setlocal cinoptions=L0,(1s,Ws,J1,j1,m1,+0
setlocal cinkeys-=0#
setlocal indentkeys-=0#

let b:undo_indent = 'setlocal cindent< cinoptions< cinkeys< indentkeys<'
