#ifndef YUGO_TOKEN_H
#define YUGO_TOKEN_H
#include "yugo/support.h"
namespace yugo {
enum class TokenKind : uint8_t {
    End,
    Newline,
    Identifier,
    Integer,
    Floating,
    String,
    // "text \( : literal text before the first interpolation; expression tokens follow.
    StringHead,
    // ) text \( : literal text between two interpolations.
    StringMiddle,
    // ) text" : literal text after the last interpolation.
    StringTail,
    Bytes,
    Byte,
    Character,
    Func,
    Class,
    Struct,
    Protocol,
    Where,
    Import,
    Public,
    Internal,
    Private,
    Enum,
    Case,
    Switch,
    Default,
    Let,
    Var,
    If,
    Else,
    While,
    For,
    In,
    Break,
    Continue,
    Return,
    Unsafe,
    Defer,
    Inout,
    Consume,
    Borrow,
    Mutating,
    True,
    False,
    Nil,
    Extension,
    Typealias,
    Init,
    Deinit,
    Static,
    Subscript,
    Const,
    Associatedtype,
    Guard,
    Type,
    Unsupported,
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    Semicolon,
    Dot,
    RangeOpen,
    RangeClosed,
    Arrow,
    At,
    Hash,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Tilde,
    Bang,
    Equal,
    IdentityEqual,
    IdentityNotEqual,
    EqualEqual,
    BangEqual,
    Less,
    Greater,
    LessEqual,
    GreaterEqual,
    AndAnd,
    OrOr,
    ShiftLeft,
    ShiftRight,
    WrapAdd,
    WrapSub,
    WrapMul,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    RemAssign,
    AndAssign,
    OrAssign,
    XorAssign,
    ShlAssign,
    ShrAssign,
    WrapAddAssign,
    WrapSubAssign,
    WrapMulAssign,
    Question,
    QuestionQuestion,
    Implies,
    // Never lexed (`out` is a contextual word): the operator of a Unary `out x`, the argument
    // for an out parameter.
    Out,
    // A register view that starts with a digit, directly after '.': a vector arrangement
    // such as 16b or 4s. Only a structured asm block accepts it; elsewhere the parser reports
    // E0109. The lexer lists the spellings of every architecture with asm blocks.
    AsmWord
};
struct Token {
    TokenKind kind = TokenKind::End;
    SourceSpan span;
    Atom atom;
};
std::string_view spelling(TokenKind kind);
TokenKind compound_operator(TokenKind kind);
bool wrapping_operator(TokenKind kind);
std::vector<std::string_view> reserved_words();
// Comments produce no tokens (a block comment's line breaks do); when `comments` is
// given, each comment's span is appended to it in source order.
std::vector<Token> lex(FileId file, const Sources& sources, Atoms& atoms, Diagnostics& diagnostics,
                       std::vector<SourceSpan>* comments = nullptr);
struct StringLiteralMap {
    std::string decoded;
    std::vector<std::pair<uint32_t, uint32_t>> breakpoints;
    uint32_t source_offset(uint32_t decoded_offset) const;
};
std::optional<StringLiteralMap> map_string_literal(std::string_view literal, uint32_t base);

}
#endif
