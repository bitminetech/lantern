#if defined(__linux__)
#define _GNU_SOURCE
#endif
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <sys/mman.h>
#include <unistd.h>
#endif

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif
#ifdef BUILDERS_LX
#define SYMBOL(name) lx_##name
#else
#define SYMBOL(name) name
#endif

#define BUILDER_LEAF(fork) SYMBOL(lantern_##fork##_node_builders)
#define NODE_RUN SYMBOL(lantern_node_run)
typedef CORE_ABI uint64_t (*builder_leaf)(const void *, void *);
#define DECLARE(fork) CORE_ABI uint64_t BUILDER_LEAF(fork)(const void *, void *);
DECLARE(phase0)
DECLARE(altair)
DECLARE(bellatrix)
DECLARE(capella)
DECLARE(deneb)
DECLARE(electra)
DECLARE(fulu)
DECLARE(gloas)

CORE_ABI uint64_t NODE_RUN(void *, void *, void *, const void *, void *, void *, void *,
                           const void *, const void *, void *, void *);

struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
};
CORE_ABI void abi_call(struct abi_ctx *);

enum {
    NODE_API = 728 + 408 + 16 * 32 + 496 + 16 * 32 + 936,
    API_ENTRY = 8192, ENTRY_CURSOR = 48, API_BUILDERS = 80,
    WORK_API_CHUNK = 20, EVENT_RESULT = 72, EVENT_API = 200, EVENT_BYTES = EVENT_API + 616,
    STREAM_DONE = 1024, STREAM_HTTP10 = 2,
    STATE_ROOM = 0x330000, RESULT_BYTES = 24, REQUEST_BYTES = 24 + 4 * 64
};
struct vector {
    uint64_t fork, control, stream, http10, scratch, extent, patches, status, request_size;
    uint8_t before[RESULT_BYTES], after[RESULT_BYTES];
    _Alignas(8) uint8_t request[REQUEST_BYTES];
};

static uint64_t get(const uint8_t *p) {
    uint64_t n;
    memcpy(&n, p, sizeof n);
    return n;
}

static void put(uint8_t *p, uint64_t n) {
    memcpy(p, &n, sizeof n);
}

static int read_bytes(FILE *file, void *out, size_t size) {
    return fread(out, 1, size, file) == size;
}

static int read_word(FILE *file, uint64_t *word) {
    uint8_t bytes[8];
    if (!read_bytes(file, bytes, sizeof bytes)) return 0;
    *word = 0;
    for (unsigned i = 0; i < sizeof bytes; ++i)
        *word |= (uint64_t)bytes[i] << (8 * i);
    return 1;
}

static int read_vector(FILE *file, struct vector *v, uint8_t *state) {
    uint64_t *fields[] = {
        &v->fork, &v->control, &v->stream, &v->http10, &v->scratch, &v->extent,
        &v->patches, &v->status, &v->request_size
    };
    for (size_t i = 0; i < sizeof fields / sizeof fields[0]; ++i)
        if (!read_word(file, fields[i])) return 0;

    if (v->fork >= 8 || v->control > 1 || v->stream > 1 || v->http10 > 1 ||
        v->extent == 0 || v->extent > STATE_ROOM || v->extent % 8 ||
        (v->request_size != 0 && v->request_size != sizeof v->request) ||
        !read_bytes(file, v->before, sizeof v->before) ||
        !read_bytes(file, v->after, sizeof v->after) ||
        !read_bytes(file, v->request, v->request_size)) return 0;

    memset(state, 0, v->extent);
    uint64_t next = 0;
    for (uint64_t i = 0; i < v->patches; ++i) {
        uint64_t offset, size;
        if (!read_word(file, &offset) || !read_word(file, &size) ||
            offset < next || offset > v->extent || size == 0 || size > v->extent - offset ||
            !read_bytes(file, state + offset, size)) return 0;
        next = offset + size;
    }
    return 1;
}

static size_t page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO info;
    GetSystemInfo(&info);
    return info.dwPageSize;
#else
    return (size_t)sysconf(_SC_PAGESIZE);
#endif
}

static void *guarded_region(size_t usable, size_t page) {
    const size_t size = usable + 2 * page;
#if defined(_WIN32)
    return VirtualAlloc(NULL, size, MEM_RESERVE | MEM_COMMIT, PAGE_NOACCESS);
#else
    void *region = mmap(NULL, size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return region == MAP_FAILED ? NULL : region;
#endif
}

static void release_region(void *address, size_t size) {
#if defined(_WIN32)
    (void)size;
    VirtualFree(address, 0, MEM_RELEASE);
#else
    munmap(address, size);
#endif
}

static int protect_data(void *address, size_t size, int writable) {
#if defined(_WIN32)
    DWORD previous;
    return VirtualProtect(address, size, writable ? PAGE_READWRITE : PAGE_READONLY, &previous) != 0;
#else
    return mprotect(address, size, writable ? PROT_READ | PROT_WRITE : PROT_READ) == 0;
#endif
}

static int protect_code(void *address, size_t size) {
#if defined(_WIN32)
    DWORD previous;
    return VirtualProtect(address, size, PAGE_EXECUTE_READ, &previous) &&
           FlushInstructionCache(GetCurrentProcess(), address, size);
#else
    __builtin___clear_cache(address, (char *)address + size);
    return mprotect(address, size, PROT_READ | PROT_EXEC) == 0;
#endif
}

static int load_body(const char *path, void *code, size_t page) {
    FILE *file = fopen(path, "rb");
    if (!file) return 0;
    size_t size = fread(code, 1, page, file);
    int complete = size && feof(file) && !ferror(file);
    fclose(file);
    return complete && protect_code(code, page);
}

static int check_controls(struct abi_ctx *ctx, unsigned variant) {
#if defined(__x86_64__)
    uint32_t mxcsr, before_mxcsr, after_mxcsr;
    uint16_t x87, before_x87, after_x87;
    __asm__ volatile ("stmxcsr %0; fnstcw %1" : "=m"(mxcsr), "=m"(x87));
    before_mxcsr = (mxcsr & ~UINT32_C(0x6000)) | (variant ? 0x4000 : 0x2000);
    before_x87 = (uint16_t)((x87 & ~0x0c00) | (variant ? 0x0800 : 0x0400));
    __asm__ volatile ("ldmxcsr %0; fldcw %1" :: "m"(before_mxcsr), "m"(before_x87) : "memory");
    abi_call(ctx);
    __asm__ volatile ("stmxcsr %0; fnstcw %1" : "=m"(after_mxcsr), "=m"(after_x87));
    __asm__ volatile ("ldmxcsr %0; fldcw %1" :: "m"(mxcsr), "m"(x87) : "memory");
    return after_mxcsr == before_mxcsr && after_x87 == before_x87;
#elif defined(__aarch64__)
    uint64_t fpcr, before_fpcr, after_fpcr, fpsr, before_fpsr, after_fpsr;
    __asm__ volatile ("mrs %0, fpcr\n\tmrs %1, fpsr" : "=r"(fpcr), "=r"(fpsr));
    before_fpcr = (fpcr & ~UINT64_C(0xc00000)) | (variant ? 0x800000 : 0x400000);
    before_fpsr = variant ? 0x19 : 0x12;
    __asm__ volatile ("msr fpcr, %0\n\tmsr fpsr, %1" :: "r"(before_fpcr), "r"(before_fpsr) : "memory");
    abi_call(ctx);
    __asm__ volatile ("mrs %0, fpcr\n\tmrs %1, fpsr" : "=r"(after_fpcr), "=r"(after_fpsr));
    __asm__ volatile ("msr fpcr, %0\n\tmsr fpsr, %1" :: "r"(fpcr), "r"(fpsr) : "memory");
    return after_fpcr == before_fpcr && after_fpsr == before_fpsr;
#elif defined(__riscv)
    unsigned long fcsr, before = variant ? 0x59 : 0x32, after;
    __asm__ volatile ("csrrw %0, fcsr, %1" : "=r"(fcsr) : "r"(before) : "memory");
    abi_call(ctx);
    __asm__ volatile ("csrrw %0, fcsr, %1" : "=r"(after) : "r"(fcsr) : "memory");
    return after == before;
#endif
}

static int leaf_case(uint8_t *readable, size_t usable, const uint8_t *copy,
                     const builder_leaf fn[8], const struct vector *v) {
    const size_t size = v->extent;
    if (!protect_data(readable, usable, 1)) return 0;
    uint8_t *state = v->control ? readable : readable + usable - size;
    memcpy(state, copy, size);
    if (!protect_data(readable, usable, 0)) return 0;
    _Alignas(8) uint8_t area[16 + RESULT_BYTES + 16];
    uint8_t redzone[16];
    memset(redzone, v->before[0], sizeof redzone);
    memcpy(area, redzone, sizeof redzone);
    memcpy(area + 16 + RESULT_BYTES, redzone, sizeof redzone);
    uint8_t *out = area + 16;
    memcpy(out, v->before, RESULT_BYTES);
    struct abi_ctx ctx = {
        .fn = (uintptr_t)fn[v->fork], .arg = {(uintptr_t)state, (uintptr_t)out}, .paint = 4096
    };
    const int controls_ok = check_controls(&ctx, (unsigned)v->control);
#if defined(__x86_64__)
    const uint64_t stack_limit = 48 + 8;
#else
    const uint64_t stack_limit = 32;
#endif
    return controls_ok && ctx.stack <= stack_limit && ctx.status == v->status && !ctx.fault &&
           !memcmp(state, copy, size) && !memcmp(area, redzone, sizeof redzone) &&
           !memcmp(area + 16 + RESULT_BYTES, redzone, sizeof redzone) &&
           !memcmp(out, v->after, RESULT_BYTES);
}

static int stream_case(uint8_t *state, uint8_t *copy, const struct vector *v) {
    _Alignas(8) uint8_t node[API_ENTRY + 720] = {0}, scratch[2][4096], action[72] = {0};
    _Alignas(8) uint8_t event[EVENT_BYTES + 24 + 1024];
    char response[65536] = {0};
    size_t response_bytes = 0;
    uint8_t *entry = node + API_ENTRY;
    const size_t state_size = v->extent, short_scratch = v->scratch;
    const uint64_t offset = v->status ? 0 : get(v->after);
    const size_t count = v->status ? 0 : get(v->after + 8);
    const uint64_t stride = v->status ? 0 : get(v->after + 16);
    const void *request = v->request_size ? v->request : NULL;
    memcpy(state, copy, state_size);
    put(node, sizeof node);
    put(node + NODE_API, API_ENTRY);
    put(node + NODE_API + 8, 1);
    put(entry, 1);
    put(entry + 8, API_BUILDERS);
    put(entry + 16, v->http10 ? STREAM_HTTP10 : 0);
    put(entry + 32, v->fork);
    put(entry + 648, 17);
    put(action, sizeof action);
    put(action + 16, WORK_API_CHUNK);

    for (unsigned i = 0; i < 256; ++i) {
        uint8_t *live_state = i % 2 ? copy : state;
        uint8_t *live_scratch = scratch[i % 2];
        memset(live_scratch, 0xa0 + (int)i, sizeof scratch[0]);
        put(live_scratch, short_scratch ? short_scratch : sizeof scratch[0]);
        memset(event, 0xb3, sizeof event);
        put(event, sizeof event);
        uint64_t status = NODE_RUN(node, NULL, NULL, action, live_state, NULL, NULL,
                                   request, NULL, live_scratch, event);
        const uint8_t *cursor = event + EVENT_API + 16;
        if (short_scratch) {
            const uint64_t bitmap = short_scratch == 16 ? 0 : 16;
            return status == 1 && get(cursor + 16) == bitmap && get(cursor + 48) == offset &&
                   get(cursor + 56) == count && get(cursor + 64) == stride &&
                   !memcmp(copy, state, state_size);
        }
        if (status || get(event + EVENT_RESULT)) {
            fprintf(stderr, "chunk %u fork %u count %zu status %llu result %llu\n", i, (unsigned)v->fork, count,
                    (unsigned long long)status, (unsigned long long)get(event + EVENT_RESULT));
            return 0;
        }
        if (memcmp(copy, state, state_size) || get(cursor + 16) != (request ? 16u : 0u) ||
            get(cursor + 48) != offset ||
            get(cursor + 56) != count ||
            get(cursor + 64) != stride) return 0;
        const size_t emitted = get(event + EVENT_BYTES + 16);
        if (emitted > sizeof event - EVENT_BYTES - 24 || emitted >= sizeof response - response_bytes)
            return 0;
        memcpy(response + response_bytes, event + EVENT_BYTES + 24, emitted);
        response_bytes += emitted;
        put(entry + 16, get(event + EVENT_API + 8));
        put(entry + 40, get(event + EVENT_API));
        memcpy(entry + ENTRY_CURSOR, cursor, 600);
        if (get(entry + 16) & STREAM_DONE) {
            if (!count) return strstr(response, "\"data\":[]}") != NULL;
            if (i == 0 || !strstr(response, "\"index\":\"0\"") || !strstr(response, "\"index\":\"128\""))
                return 0;
            if (request)
                return strstr(response, "\"index\":\"66\"") && !strstr(response, "\"index\":\"1\"");
            return strstr(response, "\"index\":\"1\"") != NULL;
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    builder_leaf fn[] = {
        BUILDER_LEAF(phase0), BUILDER_LEAF(altair), BUILDER_LEAF(bellatrix), BUILDER_LEAF(capella),
        BUILDER_LEAF(deneb), BUILDER_LEAF(electra), BUILDER_LEAF(fulu), BUILDER_LEAF(gloas)
    };
    if (argc != 2 && argc != 10) return 2;
    const int mapped = argc == 10;
    FILE *file = fopen(argv[1], "rb");
    uint8_t magic[8];
    uint64_t preset, rows;
    if (!file || !read_bytes(file, magic, sizeof magic) || memcmp(magic, "NODEBLD1", sizeof magic) ||
        !read_word(file, &preset) || preset != BUILDERS_MAINNET ||
        !read_word(file, &rows) || rows == 0) {
        fprintf(stderr, "Invalid Node builder corpus: %s\n", argv[1]);
        return 2;
    }
    const size_t page = page_size();
    const size_t usable = (STATE_ROOM + page - 1) / page * page;
    uint8_t *readable = guarded_region(usable, page);
    uint8_t *copy = malloc(STATE_ROOM), *state = malloc(STATE_ROOM);
    if (!readable || !copy || !state) return 2;
    uint8_t *code = NULL;
    if (mapped) {
        code = guarded_region(8 * page, page);
        if (!code || !protect_data(code + page, 8 * page, 1)) return 2;
        for (unsigned fork = 0; fork < 8; ++fork) {
            uint8_t *pc = code + (1 + fork) * page;
            if (!load_body(argv[2 + fork], pc, page)) return 2;
            fn[fork] = (builder_leaf)(uintptr_t)pc;
        }
    }
    int passed = 1;
    unsigned streams = 0;
    for (uint64_t i = 0; i < rows; ++i) {
        struct vector v;
        if (!read_vector(file, &v, copy)) {
            fprintf(stderr, "Invalid Node builder vector %llu\n", (unsigned long long)i);
            return 2;
        }
        if (!leaf_case(readable + page, usable, copy, fn, &v)) {
            fprintf(stderr, "Node builder leaf failed for vector %llu\n", (unsigned long long)i);
            passed = 0;
        }
        if (!mapped && v.stream) {
            ++streams;
            if (!stream_case(state, copy, &v)) {
                fprintf(stderr, "Node builder stream failed for vector %llu\n", (unsigned long long)i);
                passed = 0;
            }
        }
    }
    if (fgetc(file) != EOF || ferror(file)) return 2;
    fclose(file);
    if (mapped) release_region(code, 10 * page);
    release_region(readable, usable + 2 * page);
    free(copy);
    free(state);
    printf("%s builder leaf vectors %llu, stream vectors %u: %s\n",
           mapped ? "mapped" : "linked", (unsigned long long)rows, streams, passed ? "PASS" : "FAIL");
    return !passed;
}
