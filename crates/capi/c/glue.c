// What the library needs of C: calls of functions that it is given, errors for each thread, threads, and output that
// goes through the same buffer as a host program's own.
#include <errno.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <time.h>

typedef uint64_t W;

W glue_call(W f, W a, W b, W c, W d, W e, W g, W h) { return ((W(*)(W, W, W, W, W, W, W))f)(a, b, c, d, e, g, h); }

static void (*at_exit)(void) = NULL;
static void run_at_exit(void) { if (at_exit) at_exit(); }
void glue_at_exit(W f) { at_exit = (void(*)(void))f; atexit(run_at_exit); }

static _Thread_local int error_code = 0;
static _Thread_local char *error_text = NULL;

void clingo_set_error(int code, char const *message) {
    char *copy = message ? strdup(message) : NULL;
    free(error_text);
    error_text = copy;
    error_code = code;
}

int clingo_error_code(void) { return error_code; }

char const *clingo_error_message(void) { return error_code ? error_text : NULL; }

void glue_write(char const *text, size_t size, int is_error) {
    FILE *file = is_error ? stderr : stdout;
    if (is_error) {
        fflush(stdout);
    }
    fwrite(text, 1, size, file);
    fflush(file);
}

// A list that a callback adds to.
typedef struct {
    W *all;
    size_t size, room;
} List;

void *glue_list_new(void) { return calloc(1, sizeof(List)); }

bool glue_list_add(W const *symbols, size_t size, void *data) {
    List *it = data;
    if (size > SIZE_MAX - it->size) {
        clingo_set_error(3, "bad allocation");
        return false;
    }
    size_t need = it->size + size;
    if (need > it->room) {
        size_t max_items = SIZE_MAX / sizeof(W);
        if (need > max_items) {
            clingo_set_error(3, "bad allocation");
            return false;
        }
        size_t room = need <= max_items / 2 ? 2 * need : need;
        W *all = realloc(it->all, room * sizeof(W));
        if (!all) {
            clingo_set_error(3, "bad allocation");
            return false;
        }
        it->all = all;
        it->room = room;
    }
    if (size > 0) {
        memcpy(it->all + it->size, symbols, size * sizeof(W));
    }
    it->size = need;
    return true;
}

W glue_list_adder(void) { return (W)glue_list_add; }
size_t glue_list_size(void *data) { return ((List *)data)->size; }
W glue_list_at(void *data, size_t at) { return ((List *)data)->all[at]; }
void glue_list_free(void *data) {
    free(((List *)data)->all);
    free(data);
}

// A lock with a condition, and a thread.
typedef struct {
    pthread_mutex_t lock;
    pthread_cond_t changed;
    pthread_t thread, own;
    int has_own;
    W run, data;
} Monitor;

void *glue_monitor_new(void) {
    Monitor *it = calloc(1, sizeof(Monitor));
    if (!it) {
        return NULL;
    }
    pthread_mutex_init(&it->lock, NULL);
    pthread_cond_init(&it->changed, NULL);
    return it;
}

void glue_monitor_free(void *data) {
    Monitor *it = data;
    pthread_mutex_destroy(&it->lock);
    pthread_cond_destroy(&it->changed);
    free(it);
}

void glue_lock(void *data) { pthread_mutex_lock(&((Monitor *)data)->lock); }
void glue_unlock(void *data) { pthread_mutex_unlock(&((Monitor *)data)->lock); }
void glue_signal(void *data) { pthread_cond_broadcast(&((Monitor *)data)->changed); }

// Waits at most this long, or without an end if the time is negative. Gives whether it was woken.
bool glue_wait(void *data, double seconds) {
    Monitor *it = data;
    if (seconds < 0) {
        return pthread_cond_wait(&it->changed, &it->lock) == 0;
    }
    if (seconds > 1e8) {
        seconds = 1e8;
    }
    struct timespec now;
    clock_gettime(CLOCK_REALTIME, &now);
    time_t add_sec = (time_t)seconds;
    long add_nsec = (long)((seconds - (double)add_sec) * 1e9);
    if (add_nsec < 0) {
        add_nsec = 0;
    } else if (add_nsec >= 1000000000L) {
        add_sec += 1;
        add_nsec -= 1000000000L;
    }
    struct timespec until = {now.tv_sec + add_sec, now.tv_nsec + add_nsec};
    if (until.tv_nsec >= 1000000000L) {
        until.tv_sec += 1;
        until.tv_nsec -= 1000000000L;
    }
    return pthread_cond_timedwait(&it->changed, &it->lock, &until) == 0;
}

static void *run(void *data) {
    Monitor *it = data;
    it->own = pthread_self();
    __atomic_store_n(&it->has_own, 1, __ATOMIC_RELEASE);
    ((void (*)(W))it->run)(it->data);
    return NULL;
}

// The search and the grounder need more room than threads have by default.
bool glue_thread_start(void *data, W f, W argument) {
    Monitor *it = data;
    it->run = f;
    it->data = argument;
    pthread_attr_t options;
    pthread_attr_init(&options);
    pthread_attr_setstacksize(&options, (size_t)64 << 20);
    int result = pthread_create(&it->thread, &options, run, it);
    pthread_attr_destroy(&options);
    return result == 0;
}

// Whether the caller is that thread.
bool glue_thread_is_own(void *data) {
    Monitor *it = data;
    return __atomic_load_n(&it->has_own, __ATOMIC_ACQUIRE) && pthread_equal(pthread_self(), it->own);
}

void glue_thread_join(void *data) { pthread_join(((Monitor *)data)->thread, NULL); }

const char *glue_environment(const char *name) { return getenv(name); }

double glue_time(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (double)now.tv_sec + (double)now.tv_nsec / 1e9;
}

double glue_cpu_time(void) {
    struct timespec now;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &now);
    return (double)now.tv_sec + (double)now.tv_nsec / 1e9;
}

// Interrupts a search after this long, cleanly cancellable when the search ends early.
typedef struct {
    uint8_t *flag;
    unsigned seconds;
    pthread_mutex_t lock;
    pthread_cond_t done;
    bool cancelled;
    pthread_t thread;
} Alarm;

static void *ring(void *data) {
    Alarm *it = data;
    struct timespec until;
    clock_gettime(CLOCK_REALTIME, &until);
    until.tv_sec += (time_t)it->seconds;
    pthread_mutex_lock(&it->lock);
    while (!it->cancelled) {
        int rc = pthread_cond_timedwait(&it->done, &it->lock, &until);
        if (rc == ETIMEDOUT) {
            if (!it->cancelled) {
                __atomic_store_n(it->flag, 1, __ATOMIC_RELAXED);
            }
            break;
        }
        if (rc != 0 && rc != EINTR) {
            break;
        }
    }
    pthread_mutex_unlock(&it->lock);
    return NULL;
}

void *glue_alarm_start(uint8_t *flag, unsigned seconds) {
    Alarm *it = calloc(1, sizeof(Alarm));
    if (!it) {
        return NULL;
    }
    it->flag = flag;
    it->seconds = seconds;
    pthread_mutex_init(&it->lock, NULL);
    pthread_cond_init(&it->done, NULL);
    if (pthread_create(&it->thread, NULL, ring, it) != 0) {
        pthread_mutex_destroy(&it->lock);
        pthread_cond_destroy(&it->done);
        free(it);
        return NULL;
    }
    return it;
}

void glue_alarm_cancel(void *data) {
    if (!data) {
        return;
    }
    Alarm *it = data;
    pthread_mutex_lock(&it->lock);
    it->cancelled = true;
    pthread_cond_broadcast(&it->done);
    pthread_mutex_unlock(&it->lock);
    pthread_join(it->thread, NULL);
    pthread_mutex_destroy(&it->lock);
    pthread_cond_destroy(&it->done);
    free(it);
}

// What the nodes of a syntax tree have, by clingo's numbers for kinds and attributes.
typedef struct {
    char const *const *names;
    size_t size;
} Names;
typedef struct {
    int attribute, type;
} Argument;
typedef struct {
    char const *name;
    Argument const *arguments;
    size_t size;
} Constructor;
typedef struct {
    Constructor const *constructors;
    size_t size;
} Constructors;

static char const *const attribute_names[] = {
    "argument", "arguments", "arity", "atom", "atoms", "atom_type",
    "bias", "body", "code", "coefficient", "comparison", "condition",
    "elements", "external", "external_type", "function", "guard", "guards",
    "head", "is_default", "left", "left_guard", "literal", "location",
    "modifier", "name", "node_u", "node_v", "operator_name", "operator_type",
    "operators", "parameters", "positive", "priority", "right", "right_guard",
    "sequence_type", "sign", "symbol", "term", "terms", "value",
    "variable", "weight", "comment_type",
};
Names g_clingo_ast_attribute_names = {attribute_names, 45};

enum { NUMBER, SYMBOL, LOCATION, STRING, AST, OPTIONAL_AST, STRING_ARRAY, AST_ARRAY };
static Argument const id_arguments[] = {{23, LOCATION}, {25, STRING}};
static Argument const variable_arguments[] = {{23, LOCATION}, {25, STRING}};
static Argument const symbolic_term_arguments[] = {{23, LOCATION}, {38, SYMBOL}};
static Argument const unary_operation_arguments[] = {{23, LOCATION}, {29, NUMBER}, {0, AST}};
static Argument const binary_operation_arguments[] = {{23, LOCATION}, {29, NUMBER}, {20, AST}, {34, AST}};
static Argument const interval_arguments[] = {{23, LOCATION}, {20, AST}, {34, AST}};
static Argument const function_arguments[] = {{23, LOCATION}, {25, STRING}, {1, AST_ARRAY}, {13, NUMBER}};
static Argument const pool_arguments[] = {{23, LOCATION}, {1, AST_ARRAY}};
static Argument const boolean_constant_arguments[] = {{41, NUMBER}};
static Argument const symbolic_atom_arguments[] = {{38, AST}};
static Argument const comparison_arguments[] = {{39, AST}, {17, AST_ARRAY}};
static Argument const guard_arguments[] = {{10, NUMBER}, {39, AST}};
static Argument const conditional_literal_arguments[] = {{23, LOCATION}, {22, AST}, {11, AST_ARRAY}};
static Argument const aggregate_arguments[] = {{23, LOCATION}, {21, OPTIONAL_AST}, {12, AST_ARRAY}, {35, OPTIONAL_AST}};
static Argument const body_aggregate_element_arguments[] = {{40, AST_ARRAY}, {11, AST_ARRAY}};
static Argument const body_aggregate_arguments[] = {{23, LOCATION}, {21, OPTIONAL_AST}, {15, NUMBER}, {12, AST_ARRAY}, {35, OPTIONAL_AST}};
static Argument const head_aggregate_element_arguments[] = {{40, AST_ARRAY}, {11, AST}};
static Argument const head_aggregate_arguments[] = {{23, LOCATION}, {21, OPTIONAL_AST}, {15, NUMBER}, {12, AST_ARRAY}, {35, OPTIONAL_AST}};
static Argument const disjunction_arguments[] = {{23, LOCATION}, {12, AST_ARRAY}};
static Argument const theory_sequence_arguments[] = {{23, LOCATION}, {36, NUMBER}, {40, AST_ARRAY}};
static Argument const theory_function_arguments[] = {{23, LOCATION}, {25, STRING}, {1, AST_ARRAY}};
static Argument const theory_unparsed_term_element_arguments[] = {{30, STRING_ARRAY}, {39, AST}};
static Argument const theory_unparsed_term_arguments[] = {{23, LOCATION}, {12, AST_ARRAY}};
static Argument const theory_guard_arguments[] = {{28, STRING}, {39, AST}};
static Argument const theory_atom_element_arguments[] = {{40, AST_ARRAY}, {11, AST_ARRAY}};
static Argument const theory_atom_arguments[] = {{23, LOCATION}, {39, AST}, {12, AST_ARRAY}, {16, OPTIONAL_AST}};
static Argument const literal_arguments[] = {{23, LOCATION}, {37, NUMBER}, {3, AST}};
static Argument const theory_operator_definition_arguments[] = {{23, LOCATION}, {25, STRING}, {33, NUMBER}, {29, NUMBER}};
static Argument const theory_term_definition_arguments[] = {{23, LOCATION}, {25, STRING}, {30, AST_ARRAY}};
static Argument const theory_guard_definition_arguments[] = {{30, STRING_ARRAY}, {39, STRING}};
static Argument const theory_atom_definition_arguments[] = {{23, LOCATION}, {5, NUMBER}, {25, STRING}, {2, NUMBER}, {39, STRING}, {16, OPTIONAL_AST}};
static Argument const rule_arguments[] = {{23, LOCATION}, {18, AST}, {7, AST_ARRAY}};
static Argument const definition_arguments[] = {{23, LOCATION}, {25, STRING}, {41, AST}, {19, NUMBER}};
static Argument const show_signature_arguments[] = {{23, LOCATION}, {25, STRING}, {2, NUMBER}, {32, NUMBER}};
static Argument const show_term_arguments[] = {{23, LOCATION}, {39, AST}, {7, AST_ARRAY}};
static Argument const minimize_arguments[] = {{23, LOCATION}, {43, AST}, {33, AST}, {40, AST_ARRAY}, {7, AST_ARRAY}};
static Argument const script_arguments[] = {{23, LOCATION}, {25, STRING}, {8, STRING}};
static Argument const program_arguments[] = {{23, LOCATION}, {25, STRING}, {31, AST_ARRAY}};
static Argument const external_arguments[] = {{23, LOCATION}, {3, AST}, {7, AST_ARRAY}, {14, AST}};
static Argument const edge_arguments[] = {{23, LOCATION}, {26, AST}, {27, AST}, {7, AST_ARRAY}};
static Argument const heuristic_arguments[] = {{23, LOCATION}, {3, AST}, {7, AST_ARRAY}, {6, AST}, {33, AST}, {24, AST}};
static Argument const project_atom_arguments[] = {{23, LOCATION}, {3, AST}, {7, AST_ARRAY}};
static Argument const project_signature_arguments[] = {{23, LOCATION}, {25, STRING}, {2, NUMBER}, {32, NUMBER}};
static Argument const defined_arguments[] = {{23, LOCATION}, {25, STRING}, {2, NUMBER}, {32, NUMBER}};
static Argument const theory_definition_arguments[] = {{23, LOCATION}, {25, STRING}, {40, AST_ARRAY}, {4, AST_ARRAY}};
static Argument const comment_arguments[] = {{23, LOCATION}, {41, STRING}, {44, NUMBER}};
static Constructor const constructors[] = {
    {"id", id_arguments, 2},
    {"variable", variable_arguments, 2},
    {"symbolic_term", symbolic_term_arguments, 2},
    {"unary_operation", unary_operation_arguments, 3},
    {"binary_operation", binary_operation_arguments, 4},
    {"interval", interval_arguments, 3},
    {"function", function_arguments, 4},
    {"pool", pool_arguments, 2},
    {"boolean_constant", boolean_constant_arguments, 1},
    {"symbolic_atom", symbolic_atom_arguments, 1},
    {"comparison", comparison_arguments, 2},
    {"guard", guard_arguments, 2},
    {"conditional_literal", conditional_literal_arguments, 3},
    {"aggregate", aggregate_arguments, 4},
    {"body_aggregate_element", body_aggregate_element_arguments, 2},
    {"body_aggregate", body_aggregate_arguments, 5},
    {"head_aggregate_element", head_aggregate_element_arguments, 2},
    {"head_aggregate", head_aggregate_arguments, 5},
    {"disjunction", disjunction_arguments, 2},
    {"theory_sequence", theory_sequence_arguments, 3},
    {"theory_function", theory_function_arguments, 3},
    {"theory_unparsed_term_element", theory_unparsed_term_element_arguments, 2},
    {"theory_unparsed_term", theory_unparsed_term_arguments, 2},
    {"theory_guard", theory_guard_arguments, 2},
    {"theory_atom_element", theory_atom_element_arguments, 2},
    {"theory_atom", theory_atom_arguments, 4},
    {"literal", literal_arguments, 3},
    {"theory_operator_definition", theory_operator_definition_arguments, 4},
    {"theory_term_definition", theory_term_definition_arguments, 3},
    {"theory_guard_definition", theory_guard_definition_arguments, 2},
    {"theory_atom_definition", theory_atom_definition_arguments, 6},
    {"rule", rule_arguments, 3},
    {"definition", definition_arguments, 4},
    {"show_signature", show_signature_arguments, 4},
    {"show_term", show_term_arguments, 3},
    {"minimize", minimize_arguments, 5},
    {"script", script_arguments, 3},
    {"program", program_arguments, 3},
    {"external", external_arguments, 4},
    {"edge", edge_arguments, 4},
    {"heuristic", heuristic_arguments, 6},
    {"project_atom", project_atom_arguments, 3},
    {"project_signature", project_signature_arguments, 4},
    {"defined", defined_arguments, 4},
    {"theory_definition", theory_definition_arguments, 4},
    {"comment", comment_arguments, 3},
};
Constructors g_clingo_ast_constructors = {constructors, 46};

char const *glue_kind_name(int kind) { return kind >= 0 && kind < 46 ? constructors[kind].name : "?"; }
char const *glue_attribute_name(int it) { return it >= 0 && it < 45 ? attribute_names[it] : "?"; }
