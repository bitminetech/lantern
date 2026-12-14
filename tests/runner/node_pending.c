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
#ifdef PENDING_LX
#define SYMBOL(name) lx_##name
#else
#define SYMBOL(name) name
#endif

#define PENDING_LEAF(fork) SYMBOL(lantern_##fork##_node_pending)
#define NODE_RUN SYMBOL(lantern_node_run)
typedef CORE_ABI uint64_t (*pending_leaf)(const void *, const void *, void *);
#define DECLARE(fork) CORE_ABI uint64_t PENDING_LEAF(fork)(const void *, const void *, void *);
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
    API_ENTRY = 8192, ENTRY_CURSOR = 48,
    WORK_API_CHUNK = 20, EVENT_RESULT = 72, EVENT_API = 200, EVENT_BYTES = EVENT_API + 616,
    STREAM_SSZ = 4, STREAM_DONE = 1024, STREAM_HTTP10 = 2,
    NO_STATE_ANSWER = 66, INVALID_ENCODING = 56, BUFFER_TOO_SMALL = 1,
    STATE_SLOT = 48, STATE_ROOM = 0x330000, RESULT_BYTES = 24
};
#if PENDING_MAINNET
enum { PAYMENT_OFFSET = 0x29c910, BUILDERS_REF = 0x29c4f8, BUILDER_WITHDRAWALS_REF = 0x29d710, PAYMENT_COUNT = 64 };
static const size_t fixed[] = {0x2901e8, 0x29c258, 0x29c268, 0x29c288, 0x29c288, 0x29c2e8, 0x29c4e8, 0x2fd740};
static const size_t deposits_ref[] = {0x29c2b8, 0x29c2c8};
#else
enum { PAYMENT_OFFSET = 0x2998, BUILDERS_REF = 0x2978, BUILDER_WITHDRAWALS_REF = 0x2d18, PAYMENT_COUNT = 16 };
static const size_t fixed[] = {0x1be8, 0x2858, 0x2868, 0x2888, 0x2888, 0x28e8, 0x2968, 0x3948};
static const size_t deposits_ref[] = {0x28b8, 0x28c8};
#endif

static const size_t stride[] = {192, 24, 16, 56, 40};
static const size_t ssz_stride[] = {192, 24, 16, 52, 36};
static const unsigned operations[] = {15, 16, 14, 78, 79};
static const size_t marker_offset[] = {80, 8, 0, 0, 24};
static const char *marker_name[] = {"amount", "amount", "source_index", "weight", "amount"};

#include "pending-vectors.h"
struct pending_kind_vector { uint64_t operation, kind; };
#include "pending-kind-vectors.h"

struct view {
    size_t offset;
    size_t count;
};

static uint64_t get(const uint8_t *p) {
    uint64_t n;
    memcpy(&n, p, sizeof n);
    return n;
}

static void put(uint8_t *p, uint64_t n) {
    memcpy(p, &n, sizeof n);
}

static int supported(unsigned fork, uint64_t kind) {
    return (fork >= 5 && kind < 3) || (fork == 7 && kind >= 3 && kind <= 4);
}

static size_t setup_state(uint8_t *state, unsigned fork, size_t count, size_t gap, struct view views[5]) {
    struct view empty[5] = {{0}};
    memcpy(views, empty, sizeof empty);
    size_t end = fixed[fork] + gap;
    if (fork >= 5) {
        for (unsigned kind = 0; kind < 3; ++kind) {
            views[kind] = (struct view){end, count};
            end += count * stride[kind];
        }
    }
    if (fork == 7) {
        views[3] = (struct view){PAYMENT_OFFSET, PAYMENT_COUNT};
        views[4] = (struct view){end, count};
        end += count * stride[4];
    }
    memset(state, 0, end);
    put(state, end);
    put(state + STATE_SLOT, 17);
    if (fork >= 5) {
        for (unsigned kind = 0; kind < 3; ++kind) {
            const size_t ref = deposits_ref[fork == 7] + 16 * kind;
            put(state + ref, views[kind].offset);
            put(state + ref + 8, views[kind].count);
        }
    }
    if (fork == 7) {
        put(state + BUILDERS_REF, views[4].offset);
        put(state + BUILDER_WITHDRAWALS_REF, views[4].offset);
        put(state + BUILDER_WITHDRAWALS_REF + 8, views[4].count);
        put(state + BUILDER_WITHDRAWALS_REF + 16, end);
    }
    for (unsigned kind = 0; kind < 5; ++kind) {
        for (size_t i = 0; i < views[kind].count; ++i) {
            uint8_t *item = state + views[kind].offset + i * stride[kind];
            for (size_t j = 0; j < stride[kind]; ++j)
                item[j] = (uint8_t)(17 * i + 3 * j + 29 * kind);
            put(item + marker_offset[kind], 1000 + i);
            if (kind == 3 || kind == 4) memset(item + (kind == 3 ? 28 : 20), 0xdd, 4);
        }
    }
    return end;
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

static int pending_kind_cases(const char *path, size_t page) {
    uint8_t *code = guarded_region(page, page);
    uint8_t *input = guarded_region(page, page);
    uint8_t *output = guarded_region(page, page);
    int ok = code && input && output;
    if (ok) {
        ok = protect_data(code + page, page, 1) && load_body(path, code + page, page)
           && protect_data(output + page, page, 1);
    }
    for (unsigned paint = 0; ok && paint < 2; ++paint) {
        uint8_t *op = input + page + (paint ? page - 8 : 0);
        uint8_t *out = output + page + (paint ? 0 : page - 8);
        for (size_t i = 0; ok && i < sizeof pending_kind_vectors / sizeof pending_kind_vectors[0]; ++i) {
            const struct pending_kind_vector *v = &pending_kind_vectors[i];
            ok = protect_data(input + page, page, 1);
            if (!ok) break;
            put(op, v->operation);
            ok = protect_data(input + page, page, 0);
            if (!ok) break;
            const int fill = 0xa5 ^ (int)paint;
            memset(output + page, fill, page);
            struct abi_ctx ctx = {
                .fn = (uintptr_t)(code + page), .arg = {(uintptr_t)op, (uintptr_t)out}, .paint = 4096
            };
            /* abi_call also paints its own stack arguments before entering the leaf. */
#if defined(__x86_64__)
            const uint64_t stack_limit = 48 + 8;
#else
            const uint64_t stack_limit = 32;
#endif
            ok = check_controls(&ctx, paint) && ctx.status == 0 && ctx.fault == 0
              && ctx.stack <= stack_limit && get(op) == v->operation && get(out) == v->kind;
            for (size_t j = 0; ok && j < page; ++j) {
                const uint8_t *byte = output + page + j;
                if (byte < out || byte >= out + 8) ok = *byte == fill;
            }
            if (!ok) fprintf(stderr, "pending kind operation %llu, placement %u failed\n",
                             (unsigned long long)v->operation, paint);
        }
    }
    if (code) release_region(code, 3 * page);
    if (input) release_region(input, 3 * page);
    if (output) release_region(output, 3 * page);
    printf("mapped pending kind %s\n", ok ? "PASS" : "FAIL");
    return !ok;
}

static int leaf_cases(uint8_t *readable, size_t usable, uint8_t *copy, const pending_leaf fn[8]) {
    for (unsigned fork = 0; fork < 8; ++fork) {
        for (size_t j = 0; j < sizeof pending_counts / sizeof pending_counts[0]; ++j) {
            for (unsigned paint = 0; paint < 2; ++paint) {
                struct view views[5];
                const size_t size = setup_state(copy, fork, pending_counts[j], pending_gaps[paint], views);
                if (!protect_data(readable, usable, 1)) return 0;
                uint8_t *state = paint ? readable : readable + usable - size;
                uint8_t *kind_slot = paint ? readable + usable - 8 : readable;
                memcpy(state, copy, size);
                for (size_t k = 0; k < sizeof pending_kinds / sizeof pending_kinds[0]; ++k) {
                    if (!protect_data(readable, usable, 1)) return 0;
                    put(kind_slot, pending_kinds[k]);
                    if (!protect_data(readable, usable, 0)) return 0;
                    _Alignas(8) uint8_t area[16 + RESULT_BYTES + 16];
                    uint8_t original[sizeof area];
                    memset(area, 0xc0 + (int)paint, sizeof area);
                    memcpy(original, area, sizeof area);
                    uint8_t *out = area + 16;
                    struct abi_ctx ctx = {
                        .fn = (uintptr_t)fn[fork],
                        .arg = {(uintptr_t)state, (uintptr_t)kind_slot, (uintptr_t)out},
                        .paint = 4096
                    };
                    const struct pending_expected *expected = &pending_vectors[fork][j][paint][k];
                    const int controls = check_controls(&ctx, paint);
#if defined(__x86_64__)
                    const uint64_t stack_limit = 48 + 8;
#else
                    const uint64_t stack_limit = 32;
#endif
                    if (!controls || ctx.stack > stack_limit || ctx.status != expected->status ||
                        ctx.fault || memcmp(state, copy, size) || get(kind_slot) != pending_kinds[k] ||
                        memcmp(area, original, 16) || memcmp(area + 40, original + 40, 16))
                        return 0;
                    if (expected->status != 0) {
                        if (memcmp(area, original, sizeof area)) return 0;
                    } else if (get(out) != expected->offset ||
                               get(out + 8) != expected->count || get(out + 16) != expected->stride) {
                        return 0;
                    }
                }
            }
        }
    }
    return 1;
}

static int ssz_body(const char *response, size_t bytes, unsigned kind, const uint8_t *state, struct view view) {
    const char *body = strstr(response, "\r\n\r\n");
    if (!body) return 0;
    body += 4;
    const size_t length = view.count * ssz_stride[kind];
    if ((size_t)(response + bytes - body) != length) return 0;
    char content_length[64];
    snprintf(content_length, sizeof content_length, "Content-Length: %zu\r\n", length);
    if (!strstr(response, content_length)) return 0;
    for (size_t i = 0; i < view.count; ++i) {
        const uint8_t *expected = state + view.offset + stride[kind] * i;
        if (kind < 3) {
            if (memcmp(body, expected, stride[kind])) return 0;
        } else {
            const size_t prefix = kind == 3 ? 28 : 20;
            if (memcmp(body, expected, prefix) ||
                memcmp(body + prefix, expected + prefix + 4, ssz_stride[kind] - prefix)) return 0;
        }
        body += ssz_stride[kind];
    }
    return 1;
}

static int json_body(const char *response, unsigned kind, struct view view) {
    if (!view.count) return strstr(response, "\"data\":[]}") != NULL;
    const char *cursor = strstr(response, "\"data\":[");
    if (!cursor) return 0;
    for (size_t i = 0; i < view.count; ++i) {
        char needle[64];
        snprintf(needle, sizeof needle, "\"%s\":\"%zu\"", marker_name[kind], 1000 + i);
        cursor = strstr(cursor, needle);
        if (!cursor) return 0;
        cursor += strlen(needle);
    }
    return 1;
}

static int stream_case(uint8_t *states[2], uint8_t *original, unsigned fork, unsigned kind,
                       size_t count, unsigned flags, size_t short_scratch) {
    _Alignas(8) uint8_t node[API_ENTRY + 720] = {0}, scratch[2][8192], action[72] = {0};
    _Alignas(8) uint8_t event[EVENT_BYTES + 24 + 1024];
    char response[65536] = {0};
    size_t response_bytes = 0;
    uint8_t *entry = node + API_ENTRY;
    struct view views[5];
    const size_t state_size = setup_state(original, fork, count, 24, views);
    const int ok = supported(fork, kind);
    put(node, sizeof node);
    put(node + NODE_API, API_ENTRY);
    put(node + NODE_API + 8, 1);
    put(entry, 1);
    put(entry + 8, operations[kind]);
    put(entry + 16, flags);
    put(entry + 32, fork);
    put(entry + 648, 17);
    put(action, sizeof action);
    put(action + 16, WORK_API_CHUNK);

    for (unsigned i = 0; i < 256; ++i) {
        uint8_t *live_state = states[i % 2];
        uint8_t *live_scratch = scratch[i % 2];
        memcpy(live_state, original, state_size);
        memset(states[1 - i % 2], 0xb0 + (int)i, state_size);
        memset(live_scratch, 0xa0 + (int)i, sizeof scratch[0]);
        memset(scratch[1 - i % 2], 0x70 + (int)i, sizeof scratch[0]);
        put(live_scratch, short_scratch ? short_scratch : sizeof scratch[0]);
        memset(event, 0xb3, sizeof event);
        put(event, sizeof event);
        uint64_t status = NODE_RUN(node, NULL, NULL, action, live_state, NULL, NULL,
                                   NULL, NULL, live_scratch, event);
        const uint8_t *cursor = event + EVENT_API + 16;
        if (memcmp(live_state, original, state_size)) return 0;
        if (short_scratch && views[kind].count)
            return status == BUFFER_TOO_SMALL;
        if (!ok) return !status && get(event + EVENT_RESULT) == INVALID_ENCODING;
        if (status || get(event + EVENT_RESULT)) {
            fprintf(stderr, "chunk %u fork %u kind %u status %llu result %llu\n", i, fork, kind,
                    (unsigned long long)status, (unsigned long long)get(event + EVENT_RESULT));
            return 0;
        }
        const size_t emitted = get(event + EVENT_BYTES + 16);
        if (emitted > sizeof event - EVENT_BYTES - 24 || emitted >= sizeof response - response_bytes)
            return 0;
        memcpy(response + response_bytes, event + EVENT_BYTES + 24, emitted);
        response_bytes += emitted;
        put(entry + 16, get(event + EVENT_API + 8));
        put(entry + 40, get(event + EVENT_API));
        memcpy(entry + ENTRY_CURSOR, cursor, 600);
        if (get(entry + 16) & STREAM_DONE) {
            if (views[kind].count * ssz_stride[kind] > 1024 && i == 0) return 0;
            return flags & STREAM_SSZ ? ssz_body(response, response_bytes, kind, original, views[kind])
                                     : json_body(response, kind, views[kind]);
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    pending_leaf fn[] = {
        PENDING_LEAF(phase0), PENDING_LEAF(altair), PENDING_LEAF(bellatrix), PENDING_LEAF(capella),
        PENDING_LEAF(deneb), PENDING_LEAF(electra), PENDING_LEAF(fulu), PENDING_LEAF(gloas)
    };
    const size_t page = page_size();
    if (argc == 2) return pending_kind_cases(argv[1], page);
    if (argc != 1 && argc != 9) return 2;
    const size_t usable = (STATE_ROOM + page - 1) / page * page;
    uint8_t *readable = guarded_region(usable, page);
    uint8_t *original = malloc(STATE_ROOM);
    if (!readable || !original) return 2;
    if (argc == 9) {
        uint8_t *code = guarded_region(8 * page, page);
        if (!code || !protect_data(code + page, 8 * page, 1)) return 2;
        for (unsigned fork = 0; fork < 8; ++fork) {
            uint8_t *pc = code + (1 + fork) * page;
            if (!load_body(argv[1 + fork], pc, page)) return 2;
            fn[fork] = (pending_leaf)(uintptr_t)pc;
        }
        const int leaf = leaf_cases(readable + page, usable, original, fn);
        release_region(code, 10 * page);
        release_region(readable, usable + 2 * page);
        free(original);
        printf("mapped pending leaves %s\n", leaf ? "PASS" : "FAIL");
        return !leaf;
    }
    const int leaf = leaf_cases(readable + page, usable, original, fn);
    release_region(readable, usable + 2 * page);
    uint8_t *states[2] = {malloc(STATE_ROOM), malloc(STATE_ROOM)};
    if (!states[0] || !states[1]) return 2;
    int streams = 1;
    for (unsigned fork = 4; fork <= 7; ++fork) {
        for (unsigned kind = 0; kind < 5; ++kind) {
            for (unsigned mode = 0; mode < 3; ++mode) {
                const unsigned flags = mode == 0 ? STREAM_SSZ : mode == 1 ? 0 : STREAM_HTTP10;
                for (size_t n = 0; n <= 37; n += 37) {
                    if (!stream_case(states, original, fork, kind, n, flags, 0)) {
                        fprintf(stderr, "pending stream fork=%u kind=%u count=%zu mode=%u failed\n", fork, kind, n, mode);
                        streams = 0;
                    }
                }
            }
        }
    }
    const int scratch_fail = stream_case(states, original, 7, 4, 37, STREAM_SSZ, 16);
    const int scratch_empty = stream_case(states, original, 7, 4, 0, STREAM_SSZ, 16);
    free(original);
    free(states[0]);
    free(states[1]);
    printf("pending leaves %s, relocated streams %s, short scratch %s, empty scratch %s\n",
           leaf ? "PASS" : "FAIL", streams ? "PASS" : "FAIL", scratch_fail ? "PASS" : "FAIL",
           scratch_empty ? "PASS" : "FAIL");
    return !(leaf && streams && scratch_fail && scratch_empty);
}
