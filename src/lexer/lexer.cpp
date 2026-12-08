#include "../integer_literal.h"
#include "yugo/token.h"
#include "yugo/unicode.h"

#include <array>
#include <cctype>

namespace yugo {
std::string_view spelling(TokenKind k) {
    using enum TokenKind;
    switch (k) {
    case End:
        return "end of file";
    case Newline:
        return "newline";
    case Identifier:
        return "identifier";
    case Integer:
        return "integer";
    case Floating:
        return "floating literal";
    case Bytes:
        return "byte literal";
    case Byte:
        return "single-byte literal";
    case Character:
        return "character literal";
    case String:
        return "string literal";
    case StringHead:
    case StringMiddle:
    case StringTail:
        return "interpolated string";
    case Defer:
        return "defer";
    case Func:
        return "func";
    case Enum:
        return "enum";
    case Case:
        return "case";
    case Switch:
        return "switch";
    case Default:
        return "default";
    case Protocol:
        return "protocol";
    case Where:
        return "where";
    case Import:
        return "import";
    case Public:
        return "public";
    case Internal:
        return "internal";
    case Private:
        return "private";
    case Class:
        return "class";
    case Struct:
        return "struct";
    case Let:
        return "let";
    case Var:
        return "var";
    case If:
        return "if";
    case Else:
        return "else";
    case While:
        return "while";
    case For:
        return "for";
    case In:
        return "in";
    case Break:
        return "break";
    case Continue:
        return "continue";
    case Return:
        return "return";
    case Unsafe:
        return "unsafe";
    case Inout:
        return "inout";
    case Consume:
        return "consume";
    case Borrow:
        return "borrow";
    case Mutating:
        return "mutating";
    case True:
        return "true";
    case False:
        return "false";
    case Nil:
        return "nil";
    case Extension:
        return "extension";
    case Typealias:
        return "typealias";
    case Init:
        return "init";
    case Deinit:
        return "deinit";
    case Static:
        return "static";
    case Subscript:
        return "subscript";
    case Const:
        return "const";
    case Associatedtype:
        return "associatedtype";
    case Guard:
        return "guard";
    case Type:
        return "type";
    case Unsupported:
        return "unsupported keyword";
    case LParen:
        return "(";
    case RParen:
        return ")";
    case LBrace:
        return "{";
    case RBrace:
        return "}";
    case LBracket:
        return "[";
    case RBracket:
        return "]";
    case Comma:
        return ",";
    case Colon:
        return ":";
    case Semicolon:
        return ";";
    case Dot:
        return ".";
    case RangeOpen:
        return "..<";
    case RangeClosed:
        return "...";
    case Arrow:
        return "->";
    case At:
        return "@";
    case Hash:
        return "#";
    case Plus:
        return "+";
    case Minus:
        return "-";
    case Star:
        return "*";
    case Slash:
        return "/";
    case Percent:
        return "%";
    case Amp:
        return "&";
    case Pipe:
        return "|";
    case Caret:
        return "^";
    case Tilde:
        return "~";
    case Bang:
        return "!";
    case Equal:
        return "=";
    case IdentityEqual:
        return "===";
    case IdentityNotEqual:
        return "!==";
    case EqualEqual:
        return "==";
    case BangEqual:
        return "!=";
    case Less:
        return "<";
    case Greater:
        return ">";
    case LessEqual:
        return "<=";
    case GreaterEqual:
        return ">=";
    case AndAnd:
        return "&&";
    case OrOr:
        return "||";
    case ShiftLeft:
        return "<<";
    case ShiftRight:
        return ">>";
    case WrapAdd:
        return "&+";
    case WrapSub:
        return "&-";
    case WrapMul:
        return "&*";
    case AddAssign:
        return "+=";
    case SubAssign:
        return "-=";
    case MulAssign:
        return "*=";
    case DivAssign:
        return "/=";
    case RemAssign:
        return "%=";
    case AndAssign:
        return "&=";
    case OrAssign:
        return "|=";
    case XorAssign:
        return "^=";
    case ShlAssign:
        return "<<=";
    case ShrAssign:
        return ">>=";
    case WrapAddAssign:
        return "&+=";
    case WrapSubAssign:
        return "&-=";
    case WrapMulAssign:
        return "&*=";
    case Question:
        return "?";
    case QuestionQuestion:
        return "??";
    case Implies:
        return "==>";
    case Out:
        return "out";
    case AsmWord:
        return "vector arrangement";
    }
    return "token";
}

TokenKind compound_operator(TokenKind kind) {
    using enum TokenKind;
    switch (kind) {
    case AddAssign:
        return Plus;
    case SubAssign:
        return Minus;
    case MulAssign:
        return Star;
    case DivAssign:
        return Slash;
    case RemAssign:
        return Percent;
    case AndAssign:
        return Amp;
    case OrAssign:
        return Pipe;
    case XorAssign:
        return Caret;
    case ShlAssign:
        return ShiftLeft;
    case ShrAssign:
        return ShiftRight;
    case WrapAddAssign:
        return WrapAdd;
    case WrapSubAssign:
        return WrapSub;
    case WrapMulAssign:
        return WrapMul;
    default:
        return kind;
    }
}
bool wrapping_operator(TokenKind kind) {
    kind = compound_operator(kind);
    return kind == TokenKind::WrapAdd || kind == TokenKind::WrapSub || kind == TokenKind::WrapMul;
}

static bool letter(unsigned char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}
static bool digit(unsigned char c) {
    return c >= '0' && c <= '9';
}
static int hex_digit(char c) {
    if (c >= '0' && c <= '9') {
        return c - '0';
    }
    if (c >= 'a' && c <= 'f') {
        return c - 'a' + 10;
    }
    if (c >= 'A' && c <= 'F') {
        return c - 'A' + 10;
    }
    return -1;
}
static std::optional<uint32_t> unicode_escape(std::string_view source, size_t& pos) {
    if (pos >= source.size() || source[pos] != '{') {
        return std::nullopt;
    }
    ++pos;
    unsigned digits = 0;
    uint32_t scalar = 0;
    while (pos < source.size() && hex_digit(source[pos]) >= 0) {
        if (digits < 6) {
            scalar = scalar * 16 + hex_digit(source[pos]);
        }
        digits = std::min(7u, digits + 1);
        ++pos;
    }
    bool valid = pos < source.size() && source[pos] == '}';
    if (valid) {
        ++pos;
    }
    if (!valid || digits < 1 || digits > 6 || !is_unicode_scalar(scalar)) {
        return std::nullopt;
    }
    return scalar;
}

// Validate the complete token before Collect, including literals in unused/proof code.
// Report one precise error per token; scanning and validation are linear and allocation-free.
static void validate_integer(std::string_view text, SourceSpan span, Diagnostics& diagnostics) {
    const auto radix = detail::integer_radix(text);
    if (text.size() == radix.prefix) {
        diagnostics.error("E0109", span, "expected digits after the integer base prefix");
        return;
    }
    for (size_t i = radix.prefix; i < text.size(); ++i) {
        const char* message = nullptr;
        if (text[i] == '_') {
            if (i == radix.prefix || i + 1 == text.size() ||
                detail::integer_digit(text[i - 1]) >= radix.base ||
                detail::integer_digit(text[i + 1]) >= radix.base) {
                message = "integer separators must be single underscores between valid digits";
            }
        } else if (detail::integer_digit(text[i]) >= radix.base) {
            message =
                "invalid digit in integer literal; use digits valid for its base (no suffixes)";
        }
        if (message) {
            span.begin += static_cast<uint32_t>(i);
            span.end = span.begin + 1;
            diagnostics.error("E0109", span, message);
            return;
        }
    }
}
// Register views that begin with a digit, for the architectures with asm blocks. arm64: the
// lane count and lane size of a vector arrangement, as in `v0.16b`. A new architecture adds
// its spellings here; the parser and Collect treat a view as an opaque word.
static bool vector_arrangement(std::string_view text) {
    for (std::string_view known : {"8b", "16b", "4h", "8h", "2s", "4s", "1d", "2d", "1q"}) {
        if (text == known) {
            return true;
        }
    }
    return false;
}
static Token character_literal(std::string_view source, size_t& pos, FileId file, Atoms& atoms,
                               Diagnostics& diagnostics, bool byte = false) {
    size_t begin = pos;
    pos += byte ? 2 : 1;
    auto span = [&](size_t start, size_t end) {
        return SourceSpan{file, static_cast<uint32_t>(start), static_cast<uint32_t>(end)};
    };
    unsigned count = 0;
    uint32_t value = 0;
    bool invalid = false;
    // Keep only one scalar, even for arbitrarily long malformed literals.
    while (pos < source.size() && source[pos] != '\'' && source[pos] != '\n' &&
           source[pos] != '\r' && !diagnostics.full()) {
        size_t start = pos;
        uint32_t scalar = 0;
        if (source[pos] != '\\') {
            auto length = utf8_length(source, pos);
            if (!length) {
                invalid = true; // The source UTF-8 scan already diagnosed this byte.
                ++pos;
                continue;
            }
            scalar = *decode_utf8_scalar(source.substr(pos, length));
            pos += length;
            if (byte && scalar > 127) {
                diagnostics.error("E0104", span(start, pos),
                                  "byte literals require ASCII or hexadecimal escapes");
                invalid = true;
                continue;
            }
        } else {
            ++pos;
            if (pos == source.size() || source[pos] == '\n' || source[pos] == '\r') {
                break;
            }
            bool valid = true;
            switch (source[pos++]) {
            case 'b':
                scalar = '\b';
                break;
            case 'f':
                scalar = '\f';
                break;
            case 'n':
                scalar = '\n';
                break;
            case 'r':
                scalar = '\r';
                break;
            case 't':
                scalar = '\t';
                break;
            case '0':
                scalar = 0;
                break;
            case '\\':
                scalar = '\\';
                break;
            case '\'':
                scalar = '\'';
                break;
            case '"':
                scalar = '"';
                break;
            case 'u': {
                auto decoded = unicode_escape(source, pos);
                valid = !byte && decoded.has_value();
                scalar = decoded.value_or(0);
                break;
            }
            case 'x':
                valid = byte && pos + 1 < source.size() &&
                        detail::integer_digit(source[pos]) < 16 &&
                        detail::integer_digit(source[pos + 1]) < 16;
                if (valid) {
                    scalar = detail::integer_digit(source[pos]) * 16 +
                             detail::integer_digit(source[pos + 1]);
                    pos += 2;
                }
                break;
            default:
                valid = false;
                break;
            }
            if (!valid) {
                diagnostics.error("E0104", span(start, pos),
                                  byte ? "invalid byte escape; use a simple escape or \\xNN "
                                         "with exactly two hexadecimal digits"
                                       : "invalid character escape; use a simple escape or "
                                         "\\u{HEX} with 1–6 hex digits denoting a Unicode scalar");
                invalid = true;
                continue;
            }
        }
        if (count == 0) {
            value = scalar;
        }
        count = std::min(2u, count + 1);
    }
    if (pos == source.size() || source[pos] != '\'') {
        diagnostics.error("E0107", span(begin, pos),
                          byte ? "unterminated byte literal" : "unterminated character literal");
    } else {
        ++pos;
        if (!invalid && count != 1) {
            diagnostics.error("E0108", span(begin, pos),
                              byte ? "a byte literal must contain exactly one byte; "
                                     "use b\"...\" for byte sequences"
                                   : "a character literal must contain exactly one Unicode scalar; "
                                     "use a double-quoted string for text");
        }
    }
    char bytes[4];
    if (byte) {
        bytes[0] = static_cast<char>(value);
        return {TokenKind::Byte, span(begin, pos), atoms.intern(std::string_view(bytes, 1))};
    }
    auto length = encode_utf8_scalar(value, bytes);
    return {TokenKind::Character, span(begin, pos), atoms.intern(std::string_view(bytes, length))};
}
namespace {
using enum TokenKind;
constexpr std::pair<std::string_view, TokenKind> keywords[] = {{"func", Func},
                                                               {"struct", Struct},
                                                               {"case", Case},
                                                               {"default", Default},
                                                               {"let", Let},
                                                               {"var", Var},
                                                               {"if", If},
                                                               {"else", Else},
                                                               {"while", While},
                                                               {"for", For},
                                                               {"in", In},
                                                               {"break", Break},
                                                               {"continue", Continue},
                                                               {"return", Return},
                                                               {"unsafe", Unsafe},
                                                               {"inout", Inout},
                                                               {"mutating", Mutating},
                                                               {"consume", Consume},
                                                               {"borrow", Borrow},
                                                               {"true", True},
                                                               {"false", False},
                                                               {"nil", Nil},
                                                               {"class", Class},
                                                               {"enum", Enum},
                                                               {"import", Import},
                                                               {"protocol", Protocol},
                                                               {"where", Where},
                                                               {"extension", Extension},
                                                               {"switch", Switch},
                                                               {"guard", Guard},
                                                               {"defer", Defer},
                                                               {"throw", Unsupported},
                                                               {"throws", Unsupported},
                                                               {"try", Unsupported},
                                                               {"typealias", Typealias},
                                                               {"public", Public},
                                                               {"private", Private},
                                                               {"internal", Internal},
                                                               {"init", Init},
                                                               {"static", Static},
                                                               {"subscript", Subscript},
                                                               {"const", Const},
                                                               {"associatedtype", Associatedtype},
                                                               {"type", Type},
                                                               {"deinit", Deinit}};
}
std::vector<std::string_view> reserved_words() {
    std::vector<std::string_view> result;
    for (const auto& keyword : keywords) {
        result.push_back(keyword.first);
    }
    return result;
}
std::vector<Token> lex(FileId file, const Sources& sources, Atoms& atoms, Diagnostics& diagnostics,
                       std::vector<SourceSpan>* comments) {
    using enum TokenKind;
    std::string_view source = sources.file(file).text;
    std::vector<Token> tokens;
    auto span = [&](size_t a, size_t b) {
        return SourceSpan{file, static_cast<uint32_t>(a), static_cast<uint32_t>(b)};
    };
    for (size_t i = 0; i < source.size() && !diagnostics.full();) {
        unsigned n = utf8_length(source, i);
        if (!n) {
            diagnostics.error("E0106", span(i, i + 1), "source is not valid UTF-8");
            n = 1;
        }
        i += n;
    }
    static constexpr std::pair<std::string_view, TokenKind> operators[] = {
        {"..<", RangeOpen},
        {"...", RangeClosed},
        {"<<=", ShlAssign},
        {">>=", ShrAssign},
        {"&+=", WrapAddAssign},
        {"&-=", WrapSubAssign},
        {"&*=", WrapMulAssign},
        {"->", Arrow},
        {"==>", Implies},
        {"===", IdentityEqual},
        {"!==", IdentityNotEqual},
        {"==", EqualEqual},
        {"!=", BangEqual},
        {"<=", LessEqual},
        {">=", GreaterEqual},
        {"&&", AndAnd},
        {"||", OrOr},
        {"<<", ShiftLeft},
        {">>", ShiftRight},
        {"&+", WrapAdd},
        {"&-", WrapSub},
        {"&*", WrapMul},
        {"+=", AddAssign},
        {"-=", SubAssign},
        {"*=", MulAssign},
        {"/=", DivAssign},
        {"%=", RemAssign},
        {"&=", AndAssign},
        {"|=", OrAssign},
        {"^=", XorAssign},
        {"??", QuestionQuestion},
        {"(", LParen},
        {")", RParen},
        {"{", LBrace},
        {"}", RBrace},
        {"[", LBracket},
        {"]", RBracket},
        {",", Comma},
        {":", Colon},
        {";", Semicolon},
        {".", Dot},
        {"@", At},
        {"#", Hash},
        {"+", Plus},
        {"-", Minus},
        {"*", Star},
        {"/", Slash},
        {"%", Percent},
        {"&", Amp},
        {"|", Pipe},
        {"^", Caret},
        {"~", Tilde},
        {"!", Bang},
        {"=", Equal},
        {"<", Less},
        {">", Greater},
        {"?", Question}};
    size_t pos = 0;
    struct Form {
        bool bytes = false, multiline = false;
        size_t hashes = 0;
        std::string indentation;
        size_t closing = 0;
    };
    struct Open {
        size_t parens;
        Form form;
    };
    std::vector<Open> interpolations;
    size_t parens = 0;
    auto newline_length = [&](size_t at) -> size_t {
        if (at >= source.size() || (source[at] != '\n' && source[at] != '\r')) {
            return 0;
        }
        return source[at] == '\r' && at + 1 < source.size() && source[at + 1] == '\n' ? 2 : 1;
    };
    auto hashes_at = [&](size_t at, size_t count) {
        return at + count <= source.size() &&
               source.substr(at, count).find_first_not_of('#') == std::string_view::npos;
    };
    auto closing = [&](size_t at, const Form& form) {
        size_t quotes = form.multiline ? 3 : 1;
        return at + quotes <= source.size() &&
               source.substr(at, quotes) == std::string_view("\"\"\"", quotes) &&
               hashes_at(at + quotes, form.hashes);
    };
    auto escape_at = [&](size_t at, const Form& form) {
        return source[at] == '\\' && hashes_at(at + 1, form.hashes);
    };
    auto closing_line = [&](size_t at, const Form& form) {
        while (at < source.size() && (source[at] == ' ' || source[at] == '\t')) {
            ++at;
        }
        return closing(at, form);
    };
    auto find_closing = [&](size_t at, Form& form) {
        size_t line = at;
        while (at < source.size()) {
            if (auto length = newline_length(at)) {
                at += length;
                line = at;
                continue;
            }
            if (escape_at(at, form)) {
                at += 1 + form.hashes;
                if (!form.bytes && at < source.size() && source[at] == '(') {
                    size_t depth = 0;
                    while (at < source.size() && !newline_length(at)) {
                        char ch = source[at++];
                        if (ch == '(') {
                            ++depth;
                        } else if (ch == ')' && --depth == 0) {
                            break;
                        } else if (ch == '"') {
                            while (at < source.size() && source[at] != '"' && !newline_length(at)) {
                                at += source[at] == '\\' ? 2 : 1;
                            }
                            at += at < source.size() && source[at] == '"' ? 1 : 0;
                        }
                    }
                } else if (at < source.size() && !newline_length(at)) {
                    ++at;
                }
                continue;
            }
            if (closing(at, form)) {
                auto prefix = source.substr(line, at - line);
                form.closing = at;
                if (prefix.find_first_not_of(" \t") == std::string_view::npos) {
                    form.indentation = std::string(prefix);
                }
                return;
            }
            ++at;
        }
    };
    auto string_body = [&](size_t begin, const Form& form, bool continuation, bool line_start) {
        std::string decoded;
        bool content = !line_start;
        while (pos < source.size()) {
            if (form.multiline && line_start) {
                line_start = false;
                size_t line = pos, text = pos;
                while (text < source.size() && (source[text] == ' ' || source[text] == '\t')) {
                    ++text;
                }
                if (closing(text, form)) {
                    pos = text;
                } else if (source.substr(line, form.indentation.size()) == form.indentation) {
                    pos = line + form.indentation.size();
                } else if (newline_length(text) || text == source.size()) {
                    pos = text; // A blank line shorter than the indentation is empty.
                } else {
                    diagnostics.emit(
                        {Severity::Error,
                         "E0111",
                         "this line of a multiline string is indented less than its closing "
                         "delimiter",
                         span(line, text),
                         {{span(form.closing, form.closing + 3 + form.hashes),
                           "the indentation of the closing delimiter is removed from every line"}},
                         {"indent every line at least as far as the closing \"\"\""},
                         {}});
                    pos = text;
                }
            }
            if (closing(pos, form)) {
                if (form.multiline && content) {
                    diagnostics.emit({Severity::Error,
                                      "E0111",
                                      "the closing \"\"\" of a multiline string must begin its "
                                      "own line",
                                      span(pos, pos + 3 + form.hashes),
                                      {},
                                      {"move the closing delimiter to the next line"},
                                      {}});
                }
                break;
            }
            if (auto length = newline_length(pos)) {
                if (!form.multiline) {
                    break;
                }
                pos += length;
                // The newline before the closing line is not part of the value.
                if (!closing_line(pos, form)) {
                    decoded += '\n';
                }
                line_start = true;
                content = false;
                continue;
            }
            content = true;
            if (!escape_at(pos, form)) {
                char ch = source[pos++];
                if (form.bytes && static_cast<unsigned char>(ch) > 127) {
                    auto length = std::max(1u, utf8_length(source, pos - 1));
                    diagnostics.error("E0104", span(pos - 1, pos - 1 + length),
                                      "byte literals require ASCII or hexadecimal escapes");
                    pos += length - 1;
                    continue;
                }
                decoded += ch;
                continue;
            }
            size_t escape = pos;
            pos += 1 + form.hashes;
            if (pos == source.size())
                break;
            if (form.multiline && newline_length(pos)) {
                pos += newline_length(pos);
                line_start = true;
                content = false;
                continue;
            }
            if (!form.bytes && source[pos] == '(') {
                ++pos;
                if (interpolations.size() >= 16) {
                    diagnostics.error("E0252", span(escape, pos),
                                      "string interpolation nests more than 16 levels");
                }
                interpolations.push_back({parens, form});
                tokens.push_back({continuation ? StringMiddle : StringHead, span(begin, pos),
                                  atoms.intern(decoded)});
                return;
            }
            switch (source[pos++]) {
            case 'x': {
                auto hex = [](char c) -> int {
                    if (c >= '0' && c <= '9') {
                        return c - '0';
                    }
                    if (c >= 'a' && c <= 'f') {
                        return c - 'a' + 10;
                    }
                    if (c >= 'A' && c <= 'F') {
                        return c - 'A' + 10;
                    }
                    return -1;
                };
                if (!form.bytes || pos + 1 >= source.size() || hex(source[pos]) < 0 ||
                    hex(source[pos + 1]) < 0) {
                    diagnostics.error(
                        "E0104", span(escape, pos),
                        "hexadecimal byte escape requires a byte literal and two hex digits");
                } else {
                    decoded += static_cast<char>(hex(source[pos]) * 16 + hex(source[pos + 1]));
                    pos += 2;
                }
                break;
            }
            case 'b':
                decoded += '\b';
                break;
            case 'f':
                decoded += '\f';
                break;
            case 'n':
                decoded += '\n';
                break;
            case 'r':
                decoded += '\r';
                break;
            case 't':
                decoded += '\t';
                break;
            case '0':
                decoded += '\0';
                break;
            case '\\':
                decoded += '\\';
                break;
            case '"':
                decoded += '"';
                break;
            case 'u': {
                auto scalar = unicode_escape(source, pos);
                if (form.bytes || !scalar) {
                    diagnostics.error("E0104", span(escape, pos),
                                      form.bytes ? "byte literals require ASCII or hexadecimal "
                                                   "escapes"
                                                 : "invalid Unicode escape; use \\u{HEX} with "
                                                   "1–6 hex digits denoting a Unicode scalar");
                    break;
                }
                char bytes[4];
                decoded.append(bytes, encode_utf8_scalar(*scalar, bytes));
                break;
            }
            default:
                diagnostics.error("E0104", span(escape, pos), "unsupported string escape");
                break;
            }
        }
        if (pos < source.size() && closing(pos, form)) {
            pos += (form.multiline ? 3 : 1) + form.hashes;
        } else {
            diagnostics.error("E0103", span(begin, pos),
                              form.multiline ? "unterminated multiline string literal"
                                             : "unterminated string literal");
        }
        tokens.push_back({continuation ? StringTail
                          : form.bytes ? Bytes
                                       : String,
                          span(begin, pos), atoms.intern(decoded)});
    };
    while (pos < source.size() && !diagnostics.full()) {
        size_t begin = pos;
        unsigned char c = source[pos];
        if (c == ' ' || c == '\t' || c == '\v' || c == '\f') {
            ++pos;
            continue;
        }
        if (c == '\n' || c == '\r') {
            ++pos;
            if (c == '\r' && pos < source.size() && source[pos] == '\n')
                ++pos;
            if (!interpolations.empty()) {
                diagnostics.error("E0103", span(begin, pos), "unterminated string interpolation");
                interpolations.clear();
            }
            tokens.push_back({Newline, span(begin, pos), {}});
            continue;
        }
        if (source.substr(pos, 2) == "//") {
            pos += 2;
            while (pos < source.size() && source[pos] != '\n' && source[pos] != '\r')
                ++pos;
            if (comments) {
                comments->push_back(span(begin, pos));
            }
            continue;
        }
        if (source.substr(pos, 2) == "/*") {
            pos += 2;
            unsigned depth = 1;
            while (pos < source.size() && depth) {
                if (source.substr(pos, 2) == "/*") {
                    ++depth;
                    pos += 2;
                } else if (source.substr(pos, 2) == "*/") {
                    --depth;
                    pos += 2;
                } else {
                    size_t begin = pos++;
                    if (source[begin] == '\r' && pos < source.size() && source[pos] == '\n')
                        ++pos;
                    if (source[begin] == '\n' || source[begin] == '\r')
                        tokens.push_back({Newline, span(begin, pos), {}});
                }
            }
            if (depth)
                diagnostics.error("E0105", span(begin, pos), "unterminated block comment");
            if (comments) {
                comments->push_back(span(begin, pos));
            }
            continue;
        }
        if (c == 'b' && pos + 1 < source.size() && source[pos + 1] == '\'') {
            tokens.push_back(character_literal(source, pos, file, atoms, diagnostics, true));
            continue;
        }
        size_t hashes = 0, quote = pos + (c == 'b' ? 1 : 0);
        while (quote < source.size() && source[quote] == '#') {
            ++hashes;
            ++quote;
        }
        bool string_start =
            (c == '"' || c == '#' || c == 'b') && quote < source.size() && source[quote] == '"';
        if (letter(c) && !string_start) {
            ++pos;
            while (pos < source.size() && (letter(source[pos]) || digit(source[pos])))
                ++pos;
            auto word = source.substr(begin, pos - begin);
            TokenKind kind = Identifier;
            for (auto [key, value] : keywords)
                if (word == key) {
                    kind = value;
                    break;
                }
            tokens.push_back({kind, span(begin, pos), atoms.intern(word)});
            continue;
        }
        if (digit(c)) {
            TokenKind kind = Integer;
            // A number directly after '.' is a tuple element index: t.0.1 must not lex 0.1.
            bool after_dot =
                !tokens.empty() && tokens.back().kind == Dot && tokens.back().span.end == begin;
            if (detail::integer_radix(source.substr(pos)).prefix) {
                pos += 2;
                while (pos < source.size() && (letter(source[pos]) || digit(source[pos])))
                    ++pos;
            } else {
                while (pos < source.size() && (digit(source[pos]) || source[pos] == '_'))
                    ++pos;
                if (!after_dot && pos + 1 < source.size() && source[pos] == '.' &&
                    digit(source[pos + 1])) {
                    kind = Floating;
                    ++pos;
                    while (pos < source.size() && (digit(source[pos]) || source[pos] == '_'))
                        ++pos;
                }
                if (!after_dot && pos < source.size() &&
                    (source[pos] == 'e' || source[pos] == 'E')) {
                    kind = Floating;
                    ++pos;
                    if (pos < source.size() && (source[pos] == '+' || source[pos] == '-'))
                        ++pos;
                    while (pos < source.size() && (digit(source[pos]) || source[pos] == '_'))
                        ++pos;
                }
                while (pos < source.size() &&
                       (letter(source[pos]) || (kind == Integer && digit(source[pos]))))
                    ++pos;
            }
            if (kind == Integer && after_dot &&
                vector_arrangement(source.substr(begin, pos - begin))) {
                kind = AsmWord;
            }
            if (kind == Integer) {
                validate_integer(source.substr(begin, pos - begin), span(begin, pos), diagnostics);
            }
            tokens.push_back(
                {kind, span(begin, pos), atoms.intern(source.substr(begin, pos - begin))});
            continue;
        }
        if (c == '\'') {
            tokens.push_back(character_literal(source, pos, file, atoms, diagnostics));
            continue;
        }
        if (c == ')' && !interpolations.empty() && parens == interpolations.back().parens) {
            auto form = std::move(interpolations.back().form);
            interpolations.pop_back();
            ++pos;
            string_body(begin, form, true, false);
            continue;
        }
        if (string_start) {
            Form form;
            form.bytes = c == 'b';
            form.hashes = hashes;
            pos = quote + 1;
            bool line_start = false;
            if (source.substr(pos, 2) == "\"\"") {
                form.multiline = true;
                pos += 2;
                size_t rest = pos;
                while (pos < source.size() && (source[pos] == ' ' || source[pos] == '\t')) {
                    ++pos;
                }
                if (auto length = newline_length(pos)) {
                    pos += length;
                    line_start = true;
                } else if (pos < source.size()) {
                    size_t end = pos;
                    while (end < source.size() && !newline_length(end)) {
                        ++end;
                    }
                    diagnostics.emit({Severity::Error,
                                      "E0111",
                                      "a multiline string's content starts on the line after "
                                      "its opening \"\"\"",
                                      span(rest, end),
                                      {},
                                      {"write single-line text as an ordinary string"},
                                      {}});
                    pos = rest;
                }
                find_closing(pos, form);
            }
            string_body(begin, form, false, line_start);
            continue;
        }
        if (c == '(') {
            ++parens;
        } else if (c == ')' && parens > 0) {
            --parens;
        }
        bool matched = false;
        for (auto [op, kind] : operators)
            if (source.substr(pos, op.size()) == op) {
                pos += op.size();
                tokens.push_back({kind, span(begin, pos), {}});
                matched = true;
                break;
            }
        if (!matched) {
            pos += std::max(1u, utf8_length(source, pos));
            diagnostics.error("E0100", span(begin, pos),
                              c >= 128 ? "identifiers must use ASCII characters in this version"
                                       : "unexpected source character");
        }
    }
    tokens.push_back({End, span(source.size(), source.size()), {}});
    return tokens;
}
}
