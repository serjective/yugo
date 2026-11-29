// Reference for the manual Yugo workload. Same text grammar, wrapping arithmetic,
// error codes, fuel and limits; explicit vectors and an arena for linked fixups.
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef REPEAT
#define REPEAT 1
#endif

typedef struct {
    int64_t start, count, line;
} Token;
typedef struct {
    int64_t op, arg, line;
} Instruction;
typedef struct {
    Instruction* data;
    size_t count, capacity;
} Code;
typedef struct Node {
    Token name;
    int64_t pc;
    struct Node* next;
} Node;
typedef struct {
    const char* text;
    size_t count, cursor;
    int64_t line;
} Scanner;
typedef struct {
    unsigned char* bytes;
    size_t count, capacity;
} Arena;
typedef struct {
    int code;
    int64_t line;
} Error;
static int fail(Error* error, int code, int64_t line) {
    *error = (Error){code, line};
    return 0;
}
static int next(Scanner* s, Token* token) {
    while (s->cursor < s->count) {
        char c = s->text[s->cursor];
        if (c == '#') {
            while (s->cursor < s->count && s->text[s->cursor] != '\n')
                ++s->cursor;
        } else if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
            s->line += c == '\n';
            ++s->cursor;
        } else {
            size_t start = s->cursor;
            while (s->cursor < s->count &&
                   (s->text[s->cursor] == 0 || !strchr(" \t\r\n#", s->text[s->cursor])))
                ++s->cursor;
            *token = (Token){(int64_t)start, (int64_t)(s->cursor - start), s->line};
            return 1;
        }
    }
    return 0;
}
static int same(Token a, Token b, const char* source) {
    return a.count == b.count && !memcmp(source + a.start, source + b.start, (size_t)a.count);
}
static int word(Token t, const char* word, const char* source) {
    return (size_t)t.count == strlen(word) && !memcmp(source + t.start, word, (size_t)t.count);
}
static int number(Token t, const char* source, int64_t* result) {
    int negative = source[t.start] == '-';
    int64_t index = negative, value = 0, limit = negative ? INT64_MIN : -INT64_MAX;
    if (index == t.count)
        return 0;
    for (; index < t.count; ++index) {
        int digit = (unsigned char)source[t.start + index] - '0';
        if (digit < 0 || digit > 9 || value < limit / 10 ||
            (value == limit / 10 && digit > -(limit % 10)))
            return 0;
        value = value * 10 - digit;
    }
    *result = negative ? value : -value;
    return 1;
}
static Node* node(Arena* arena, Token name, int64_t pc, Node* next) {
    if (sizeof(Node) > arena->capacity - arena->count)
        return NULL;
    Node* result = (Node*)(arena->bytes + arena->count);
    arena->count += sizeof(Node);
    *result = (Node){name, pc, next};
    return result;
}
static int append(Code* code, Instruction instruction) {
    if (code->count == code->capacity) {
        size_t capacity = code->capacity ? code->capacity * 2 : 4;
        Instruction* data = malloc(capacity * sizeof(*data));
        if (!data)
            return 0;
        if (code->count)
            memcpy(data, code->data, code->count * sizeof(*data));
        free(code->data);
        code->data = data;
        code->capacity = capacity;
    }
    code->data[code->count++] = instruction;
    return 1;
}
static int compile(const char* source, size_t count, Code* code, Error* error) {
    Arena arena = {malloc(count ? count * 48 : 1), 0, count * 48};
    if (!arena.bytes)
        return fail(error, 1, 1);
    Scanner scanner = {source, count, 0, 1};
    Node *labels = NULL, *fixups = NULL;
    Token token;
    int okay = 0;
    while (next(&scanner, &token)) {
        if (source[token.start] == ':') {
            Token name = {token.start + 1, token.count - 1, token.line};
            if (!name.count) {
                fail(error, 2, token.line);
                goto done;
            }
            for (Node* p = labels; p; p = p->next)
                if (same(p->name, name, source)) {
                    fail(error, 2, token.line);
                    goto done;
                }
            Node* p = node(&arena, name, (int64_t)code->count, labels);
            if (!p) {
                fail(error, 1, token.line);
                goto done;
            }
            labels = p;
        } else {
            const char* names[] = {"push", "add",   "sub",  "mul",   "div", "dup",
                                   "load", "store", "jump", "jzero", "ret"};
            int op = 0;
            int64_t arg = 0;
            for (int i = 0; i < 11; ++i)
                if (word(token, names[i], source))
                    op = i + 1;
            if (!op) {
                fail(error, 2, token.line);
                goto done;
            }
            if (op == 1 || op == 7 || op == 8 || op == 9 || op == 10) {
                Token operand;
                if (!next(&scanner, &operand)) {
                    fail(error, 2, scanner.line);
                    goto done;
                }
                if (op == 9 || op == 10) {
                    Node* p = node(&arena, operand, (int64_t)code->count, fixups);
                    if (!p) {
                        fail(error, 1, token.line);
                        goto done;
                    }
                    fixups = p;
                } else if (!number(operand, source, &arg) || (op != 1 && (arg < 0 || arg >= 64))) {
                    fail(error, 3, operand.line);
                    goto done;
                }
            }
            if (code->count >= 65536) {
                fail(error, 8, token.line);
                goto done;
            }
            if (!append(code, (Instruction){op, arg, token.line})) {
                fail(error, 1, token.line);
                goto done;
            }
        }
    }
    for (Node* fixup = fixups; fixup; fixup = fixup->next) {
        Node* label = labels;
        while (label && !same(label->name, fixup->name, source))
            label = label->next;
        if (!label) {
            fail(error, 2, fixup->name.line);
            goto done;
        }
        code->data[fixup->pc].arg = label->pc;
    }
    okay = 1;
done:
    free(arena.bytes);
    return okay;
}
static int push(int64_t** stack, size_t* count, size_t* capacity, int64_t value) {
    if (*count == *capacity) {
        size_t size = *capacity ? *capacity * 2 : 4;
        int64_t* data = malloc(size * sizeof(*data));
        if (!data)
            return 0;
        if (*count)
            memcpy(data, *stack, *count * sizeof(*data));
        free(*stack);
        *stack = data;
        *capacity = size;
    }
    (*stack)[(*count)++] = value;
    return 1;
}
static int run(const Code* code, int64_t* result, Error* error) {
    int64_t locals[64] = {0}, *stack = NULL, pc = 0;
    size_t count = 0, capacity = 0, steps = 0;
    int okay = 0;
    while (pc >= 0 && (uint64_t)pc < code->count) {
        Instruction in = code->data[pc++];
        int64_t value = 0;
        int do_push = 0;
        if (steps++ >= 1000000) {
            fail(error, 6, in.line);
            goto done;
        }
        if (in.op == 1) {
            value = in.arg;
            do_push = 1;
        } else if (in.op >= 2 && in.op <= 5) {
            if (count < 2) {
                fail(error, 5, in.line);
                goto done;
            }
            int64_t right = stack[--count], left = stack[--count];
            do_push = 1;
            if (in.op == 2)
                value = (int64_t)((uint64_t)left + (uint64_t)right);
            else if (in.op == 3)
                value = (int64_t)((uint64_t)left - (uint64_t)right);
            else if (in.op == 4)
                value = (int64_t)((uint64_t)left * (uint64_t)right);
            else {
                if (!right || (left == INT64_MIN && right == -1)) {
                    fail(error, 7, in.line);
                    goto done;
                }
                value = left / right;
            }
        } else if (in.op == 6) {
            if (!count) {
                fail(error, 5, in.line);
                goto done;
            }
            value = stack[count - 1];
            do_push = 1;
        } else if (in.op == 7 || in.op == 8) {
            if (in.arg < 0 || in.arg >= 64) {
                fail(error, 4, in.line);
                goto done;
            }
            if (in.op == 7) {
                value = locals[in.arg];
                do_push = 1;
            } else {
                if (!count) {
                    fail(error, 5, in.line);
                    goto done;
                }
                locals[in.arg] = stack[--count];
            }
        } else if (in.op == 9 || in.op == 10) {
            if (in.arg < 0 || (uint64_t)in.arg >= code->count) {
                fail(error, 4, in.line);
                goto done;
            }
            if (in.op == 9)
                pc = in.arg;
            else {
                if (!count) {
                    fail(error, 5, in.line);
                    goto done;
                }
                if (!stack[--count])
                    pc = in.arg;
            }
        } else if (in.op == 11) {
            if (!count) {
                fail(error, 5, in.line);
                goto done;
            }
            *result = stack[--count];
            okay = 1;
            goto done;
        } else {
            fail(error, 4, in.line);
            goto done;
        }
        if (do_push && !push(&stack, &count, &capacity, value)) {
            fail(error, 1, in.line);
            goto done;
        }
    }
    fail(error, 4, 0);
done:
    free(stack);
    return okay;
}
int main(void) {
    char* source = NULL;
    size_t count = 0, capacity = 0;
    int byte, status = 0;
    Error error = {0};
    Code code = {0};
    while ((byte = getchar()) != EOF) {
        if (count >= 1048576) {
            fail(&error, 8, 0);
            status = 1;
            goto done;
        }
        if (count == capacity) {
            size_t size = capacity ? capacity * 2 : 4;
            char* data = realloc(source, size);
            if (!data) {
                fail(&error, 1, 0);
                status = 1;
                goto done;
            }
            source = data;
            capacity = size;
        }
        source[count++] = (char)byte;
    }
    if (!compile(source, count, &code, &error)) {
        status = 2;
        goto done;
    }
    int64_t value = 0;
    for (int i = 0; i < REPEAT; ++i)
        if (!run(&code, &value, &error)) {
            status = 3;
            goto done;
        }
    printf("%" PRId64 "\n", value);
done:
    if (status)
        printf("bytecode error (code, line):\n%d %" PRId64 "\n", error.code, error.line);
    free(code.data);
    free(source);
    return status;
}
