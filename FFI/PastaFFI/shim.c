/* A plain C ABI over the PastaFFI shared object, so a ctypes caller never handles a
   `lean_object *`. The `lean_*` helpers used here are `static inline` in lean.h and so
   have no symbol to bind to from ctypes, which is why this layer exists. */
#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Lean `String -> String -> IO String` and `IO String`. */
extern lean_object * pasta_call (lean_object *fn, lean_object *args_json, lean_object *world);
extern lean_object * pasta_names(lean_object *world);

/* Not declared in lean.h; the symbol is in the shared runtime. */
extern void          lean_initialize_runtime_module(void);
extern lean_object * initialize_pasta_x2dffi_PastaFFI(uint8_t builtin, lean_object *world);

static int initialised = 0;

/* Returns 0 on success. Safe to call more than once. */
int pasta_init(void) {
    if (initialised) return 0;
    lean_initialize_runtime_module();
    lean_object *res = initialize_pasta_x2dffi_PastaFFI(1, lean_io_mk_world());
    if (!lean_io_result_is_ok(res)) { lean_dec(res); return 1; }
    lean_dec_ref(res);
    lean_io_mark_end_initialization();
    initialised = 1;
    return 0;
}

/* Copies out of the Lean heap and releases the IO result, so the returned string
   outlives any Lean GC. Release it with `pasta_free_c`. */
static char *take_io_string(lean_object *res, const char *on_error) {
    if (!lean_io_result_is_ok(res)) {
        lean_dec(res);
        return strdup(on_error);
    }
    char *copy = strdup(lean_string_cstr(lean_io_result_get_value(res)));
    lean_dec_ref(res);
    return copy;
}

char *pasta_call_c(const char *fn, const char *args_json) {
    if (pasta_init() != 0)
        return strdup("{\"ok\": false, \"error\": \"Lean runtime initialisation failed\"}");
    lean_object *res = pasta_call(lean_mk_string(fn), lean_mk_string(args_json),
                                  lean_io_mk_world());
    return take_io_string(res, "{\"ok\": false, \"error\": \"pasta_call failed at the IO level\"}");
}

char *pasta_names_c(void) {
    if (pasta_init() != 0) return NULL;
    return take_io_string(pasta_names(lean_io_mk_world()), "[]");
}

void pasta_free_c(char *s) { free(s); }
