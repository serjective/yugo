" Vim syntax file
" Language:    Yugo
" Maintainer:  The Yugo project (editors/nvim)
"
" A fallback for the moments before the language server attaches. yugo-lsp semantic
" tokens refine it (contextual words used as names, types, functions, properties).
" tests/nvim.cpp checks that every lexer keyword and parser contextual word is here.

if exists('b:current_syntax')
  finish
endif

let s:cpo_save = &cpo
set cpo&vim

" Reserved words (src/lexer/lexer.cpp).
syn keyword yugoConditional if else switch guard where
syn keyword yugoRepeat while for in
syn keyword yugoStatement break continue return defer
syn keyword yugoKeyword func struct case default let var unsafe inout mutating consume borrow
syn keyword yugoKeyword enum import protocol extension typealias public private internal init
syn keyword yugoKeyword static subscript const associatedtype type deinit
syn keyword yugoBoolean true false
syn keyword yugoConstant nil
syn keyword yugoUnsupported class throw throws try
" Contextual words (src/parser/parser.cpp); names elsewhere.
syn keyword yugoContextual union module attribute safe package noncopyable immovable scoped borrowing consuming
syn keyword yugoContextual async await become spec proof ghost select yield yields from as any mut
syn keyword yugoContextual forall exists requires ensures modifies decreases invariant
syn keyword yugoContextual model refinement state operation next preserve bind to returns trace predicate apply
syn keyword yugoContextual effect uses owned provide handler suspend region scratch extent of Sized Owned Movable Storable
syn keyword yugoContextual asm out lateout sym zeroed
syn keyword yugoSelf self Self

syn match yugoType /\<[A-Z][A-Za-z0-9_]*\>/
syn match yugoType /\<\%([iu]\%(8\|16\|32\|64\)\|f16\|bf16\|f32\|f64\)\>/
syn match yugoFunction /\<[a-z_][A-Za-z0-9_]*\ze\s*\%(<[^>]*>\)\=(/
syn match yugoAttribute /@[A-Za-z_][A-Za-z0-9_]*/
" Loop labels: `outer: for`, `break outer`.
syn match yugoLabel /\<\h\w*\ze\s*:\s*\%(while\|for\|const\s\+for\)\>/
syn match yugoLabel /\%(\<break\|\<continue\)\s\+\zs\h\w*/
syn match yugoDirective /#[A-Za-z_][A-Za-z0-9_]*/

" Integers with base prefixes and between-digit underscores, and decimal floats.
syn match yugoNumber /\<0[xX][0-9A-Fa-f]\+\%(_[0-9A-Fa-f]\+\)*\>/
syn match yugoNumber /\<0[oO][0-7]\+\%(_[0-7]\+\)*\>/
syn match yugoNumber /\<0[bB][01]\+\%(_[01]\+\)*\>/
syn match yugoNumber /\<\d\+\%(_\d\+\)*\>/
syn match yugoFloat /\<\d\+\%(_\d\+\)*\.\d\+\%(_\d\+\)*\%([eE][+-]\=\d\+\)\=\>/

" Strings, byte strings, escapes and \( ... ) interpolation.
syn match yugoEscape /\\[0bnrtf\\"'"]/ contained
syn match yugoEscape /\\x\x\x/ contained
syn match yugoEscape /\\u{\x\+}/ contained
syn region yugoInterpolation matchgroup=yugoInterpolationDelimiter start=/\\(/ end=/)/ contained contains=TOP
syn region yugoString start=/b\="/ skip=/\\\\\|\\"/ end=/"/ end=/$/ contains=yugoEscape,yugoInterpolation
" Multiline """...""" and raw #"..."# literals; a raw escape repeats the #s (\#n).
syn region yugoString start=/b\="""/ skip=/\\\\\|\\"/ end=/"""/ contains=yugoEscape,yugoInterpolation
syn region yugoString start=/b\=\z(#\+\)"/ end=/"\z1/ end=/$/ contains=yugoRawEscape
syn region yugoString start=/b\=\z(#\+\)"""/ end=/"""\z1/ contains=yugoRawEscape
syn match yugoRawEscape /\\#\+\%(x\x\x\|.\)/ contained
syn match yugoCharacter /'\%(\\.\|\\u{\x\+}\|[^'\\]\)'/ contains=yugoEscape

syn match yugoByte /\<b'\%(\\x\x\x\|\\[0bnrtf\\'"]\|[^'\\\r\n]\)'/ contains=yugoEscape

" Comments; block comments nest.
syn keyword yugoTodo TODO FIXME XXX NOTE contained
syn match yugoComment "//.*$" contains=yugoTodo,@Spell
syn region yugoBlockComment start="/\*" end="\*/" contains=yugoBlockComment,yugoTodo,@Spell fold

syn region yugoBlock start="{" end="}" transparent fold

hi def link yugoConditional Conditional
hi def link yugoRepeat Repeat
hi def link yugoStatement Statement
hi def link yugoKeyword Keyword
hi def link yugoContextual Keyword
hi def link yugoUnsupported Error
hi def link yugoBoolean Boolean
hi def link yugoConstant Constant
hi def link yugoSelf Special
hi def link yugoType Type
hi def link yugoFunction Function
hi def link yugoAttribute PreProc
hi def link yugoLabel Label
hi def link yugoDirective Macro
hi def link yugoNumber Number
hi def link yugoFloat Float
hi def link yugoString String
hi def link yugoCharacter Character
hi def link yugoByte Character
hi def link yugoEscape SpecialChar
hi def link yugoRawEscape SpecialChar
hi def link yugoInterpolationDelimiter Delimiter
hi def link yugoComment Comment
hi def link yugoBlockComment Comment
hi def link yugoTodo Todo

let b:current_syntax = 'yugo'

let &cpo = s:cpo_save
unlet s:cpo_save
