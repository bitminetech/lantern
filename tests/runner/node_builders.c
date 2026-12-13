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
    ITEM_BYTES = 96, STATE_SLOT = 48, STATE_ROOM = 0x330000, RESULT_BYTES = 24
};
#if BUILDERS_MAINNET
enum { BUILDERS_REF = 0x29c4f8, NEXT_REF = 0x29d710, GLOAS_FIXED = 0x2fd740 };
static const size_t fixed[] = {0x2901e8, 0x29c258, 0x29c268, 0x29c288, 0x29c288, 0x29c2e8, 0x29c4e8, GLOAS_FIXED};
#else
enum { BUILDERS_REF = 0x2978, NEXT_REF = 0x2d18, GLOAS_FIXED = 0x3948 };
static const size_t fixed[] = {0x1be8, 0x2858, 0x2868, 0x2888, 0x2888, 0x28e8, 0x2968, GLOAS_FIXED};
#endif

static uint64_t get(const uint8_t *p) {
    uint64_t n;
    memcpy(&n, p, sizeof n);
    return n;
}

static void put(uint8_t *p, uint64_t n) {
    memcpy(p, &n, sizeof n);
}

static size_t setup_state(uint8_t *state, unsigned fork, size_t items, size_t gap, unsigned paint) {
    const size_t offset = fixed[fork] + gap;
    const size_t end = offset + items * ITEM_BYTES;
    const size_t extent = end + 32;
    memset(state, 0, extent);
    put(state, extent);
    put(state + STATE_SLOT, 17);
    if (fork == 7) {
        put(state + BUILDERS_REF, offset);
        put(state + BUILDERS_REF + 8, items);
        put(state + NEXT_REF, end);
        for (size_t i = 0; i < items; ++i) {
            uint8_t *builder = state + offset + i * ITEM_BYTES;
            builder[0] = (uint8_t)i;
            builder[48] = (uint8_t)(i + 1);
            memset(builder + 49, (int)(i + 2), 20);
            memset(builder + 69, (int)paint, 3);
            put(builder + 72, 10000 + i);
            put(builder + 80, 0);
            put(builder + 88, i % 2 ? UINT64_MAX : 900 + i);
        }
    }
    return extent;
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

static int leaf_cases(uint8_t *readable, size_t usable, uint8_t *copy, const builder_leaf fn[8]) {
    const struct {size_t count, gap;} cases[] = {{0, 0}, {0, 24}, {1, 0}, {17, 72}, {129, 16}};
    for (unsigned fork = 0; fork < 8; ++fork) {
        for (size_t j = 0; j < (fork == 7 ? sizeof cases / sizeof cases[0] : 1); ++j) {
            for (unsigned paint = 0; paint < 2; ++paint) {
                const size_t size = setup_state(copy, fork, cases[j].count, cases[j].gap, 0x32 + paint);
                if (!protect_data(readable, usable, 1)) return 0;
                uint8_t *state = paint ? readable : readable + usable - size;
                memcpy(state, copy, size);
                if (!protect_data(readable, usable, 0)) return 0;
                _Alignas(8) uint8_t area[16 + RESULT_BYTES + 16];
                uint8_t original[sizeof area];
                memset(area, 0xc0 + (int)paint, sizeof area);
                memcpy(original, area, sizeof area);
                uint8_t *out = area + 16;
                struct abi_ctx ctx = {
                    .fn = (uintptr_t)fn[fork], .arg = {(uintptr_t)state, (uintptr_t)out},
                    .paint = 4096
                };
                const int controls_ok = check_controls(&ctx, paint);
#if defined(__x86_64__)
                const uint64_t stack_limit = 48 + 8;
#else
                const uint64_t stack_limit = 32;
#endif
                if (!controls_ok || ctx.stack > stack_limit || ctx.status != (fork == 7 ? 0u : 66u) || ctx.fault || memcmp(state, copy, size) ||
                    memcmp(area, original, 16) || memcmp(area + 40, original + 40, 16))
                    return 0;
                if (fork < 7) {
                    if (memcmp(area, original, sizeof area)) return 0;
                } else if (get(out) != fixed[fork] + cases[j].gap || get(out + 8) != cases[j].count ||
                           get(out + 16) != ITEM_BYTES) {
                    return 0;
                }
            }
        }
    }
    return 1;
}

static int stream_case(uint8_t *state, uint8_t *copy, unsigned fork, size_t count, int filter, int http10,
                       size_t short_scratch) {
    _Alignas(8) uint8_t node[API_ENTRY + 720] = {0}, scratch[2][4096], action[72] = {0};
    _Alignas(8) uint8_t event[EVENT_BYTES + 24 + 1024];
    _Alignas(8) uint8_t request[24 + 4 * 64] = {0};
    char response[65536] = {0};
    size_t response_bytes = 0;
    uint8_t *entry = node + API_ENTRY;
    const size_t state_size = setup_state(state, fork, count, 24, 0x71);
    memcpy(copy, state, state_size);
    put(node, sizeof node);
    put(node + NODE_API, API_ENTRY);
    put(node + NODE_API + 8, 1);
    put(entry, 1);
    put(entry + 8, API_BUILDERS);
    put(entry + 16, http10 ? STREAM_HTTP10 : 0);
    put(entry + 32, fork);
    put(entry + 648, 17);
    put(action, sizeof action);
    put(action + 16, WORK_API_CHUNK);
    if (filter) {
        put(request, sizeof request);
        put(request + 8, 24);
        put(request + 16, sizeof request - 24);
        put(request + 24, 1);
        put(request + 32, 0);
        put(request + 88, 2);
        request[104] = 66;
        put(request + 152, 1);
        put(request + 160, 128);
        put(request + 216, 1);
        put(request + 224, UINT64_MAX);
    }

    for (unsigned i = 0; i < 256; ++i) {
        uint8_t *live_state = i % 2 ? copy : state;
        uint8_t *live_scratch = scratch[i % 2];
        memset(live_scratch, 0xa0 + (int)i, sizeof scratch[0]);
        put(live_scratch, short_scratch ? short_scratch : sizeof scratch[0]);
        memset(event, 0xb3, sizeof event);
        put(event, sizeof event);
        uint64_t status = NODE_RUN(node, NULL, NULL, action, live_state, NULL, NULL,
                                   filter ? request : NULL, NULL, live_scratch, event);
        const uint8_t *cursor = event + EVENT_API + 16;
        if (short_scratch) {
            const uint64_t bitmap = short_scratch == 16 ? 0 : 16;
            return status == 1 && get(cursor + 16) == bitmap && get(cursor + 48) == GLOAS_FIXED + 24u &&
                   get(cursor + 56) == count && get(cursor + 64) == ITEM_BYTES &&
                   !memcmp(copy, state, state_size);
        }
        if (status || get(event + EVENT_RESULT)) {
            fprintf(stderr, "chunk %u fork %u count %zu status %llu result %llu\n", i, fork, count,
                    (unsigned long long)status, (unsigned long long)get(event + EVENT_RESULT));
            return 0;
        }
        if (memcmp(copy, state, state_size) || get(cursor + 16) != (filter ? 16u : 0u) ||
            get(cursor + 48) != (fork == 7 ? GLOAS_FIXED + 24u : 0u) ||
            get(cursor + 56) != (fork == 7 ? count : 0u) ||
            get(cursor + 64) != (fork == 7 ? ITEM_BYTES : 0)) return 0;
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
            if (filter)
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
    if (argc != 1 && argc != 9) return 2;
    const size_t page = page_size();
    const size_t usable = (STATE_ROOM + page - 1) / page * page;
    uint8_t *readable = guarded_region(usable, page);
    uint8_t *copy = malloc(STATE_ROOM);
    if (!readable || !copy) return 2;
    if (argc == 9) {
        uint8_t *code = guarded_region(8 * page, page);
        if (!code || !protect_data(code + page, 8 * page, 1)) return 2;
        for (unsigned fork = 0; fork < 8; ++fork) {
            uint8_t *pc = code + (1 + fork) * page;
            if (!load_body(argv[1 + fork], pc, page)) return 2;
            fn[fork] = (builder_leaf)(uintptr_t)pc;
        }
        const int leaf = leaf_cases(readable + page, usable, copy, fn);
        release_region(code, 10 * page);
        release_region(readable, usable + 2 * page);
        free(copy);
        printf("mapped builder leaves %s\n", leaf ? "PASS" : "FAIL");
        return !leaf;
    }
    const int leaf = leaf_cases(readable + page, usable, copy, fn);
    release_region(readable, usable + 2 * page);
    uint8_t *state = malloc(STATE_ROOM);
    if (!state) return 2;
    const int absent = stream_case(state, copy, 6, 0, 0, 0, 0);
    const int empty = stream_case(state, copy, 7, 0, 0, 0, 0);
    const int listed = stream_case(state, copy, 7, 129, 0, 0, 0);
    const int filtered = stream_case(state, copy, 7, 129, 1, 0, 0);
    const int old_http = stream_case(state, copy, 7, 129, 1, 1, 0);
    const int short_bitmap = stream_case(state, copy, 7, 129, 1, 0, 16);
    const int short_table = stream_case(state, copy, 7, 129, 1, 0, 40);
    free(copy);
    free(state);
    printf("builder leaf %s, pre-Gloas %s, empty %s, listed %s, filtered %s, HTTP/1.0 %s, short scratch %s\n",
           leaf ? "PASS" : "FAIL", absent ? "PASS" : "FAIL", empty ? "PASS" : "FAIL",
           listed ? "PASS" : "FAIL", filtered ? "PASS" : "FAIL", old_http ? "PASS" : "FAIL",
           short_bitmap && short_table ? "PASS" : "FAIL");
    return !(leaf && absent && empty && listed && filtered && old_http && short_bitmap && short_table);
}
