// The one function of the interface that takes any number of arguments. All others are in the libraries that this one
// passes on.
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct {
    char const *name;
    struct {
        int attribute, type;
    } const *arguments;
    size_t size;
} Constructor;

extern struct {
    Constructor const *constructors;
    size_t size;
} g_clingo_ast_constructors;

void clingo_set_error(int code, char const *message);
void *glue_ast_new(int kind);
void glue_ast_put(void *ast, int attribute, int type, uint64_t value, size_t size);

enum { NUMBER, SYMBOL, LOCATION, STRING, AST, OPTIONAL_AST, STRING_ARRAY, AST_ARRAY };

bool clingo_ast_build(int kind, void **ast, ...) {
    if (!ast || kind < 0 || (size_t)kind >= g_clingo_ast_constructors.size) {
        clingo_set_error(2, "invalid ast kind or null output pointer");
        return false;
    }
    va_list all;
    va_start(all, ast);
    Constructor const *it = &g_clingo_ast_constructors.constructors[kind];
    void *out = glue_ast_new(kind);
    for (size_t i = 0; i < it->size; ++i) {
        int type = it->arguments[i].type;
        uint64_t value = type == NUMBER   ? (uint64_t)(int64_t)va_arg(all, int)
                         : type == SYMBOL ? va_arg(all, uint64_t)
                                          : (uint64_t)va_arg(all, void *);
        size_t size = type >= STRING_ARRAY ? va_arg(all, size_t) : 0;
        glue_ast_put(out, it->arguments[i].attribute, type, value, size);
    }
    va_end(all);
    *ast = out;
    return true;
}
