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

#if defined(ALL_ZERO_LX)
#define BELLATRIX(name) lx_lantern_bellatrix_##name
#else
#define BELLATRIX(name) lantern_bellatrix_##name
#endif

extern const uint8_t BELLATRIX(types)[];
CORE_ABI uint64_t BELLATRIX(is_merge_transition_complete)(const void *, void *);
CORE_ABI uint64_t BELLATRIX(is_merge_transition_block)(const void *, const void *, void *);
CORE_ABI uint64_t BELLATRIX(is_execution_enabled)(const void *, const void *, void *);

struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
};
CORE_ABI void abi_call(struct abi_ctx *ctx);

enum {
    DESC_NODES = 8, DESC_FIELDS = 24, DESC_ROOT = 40,
    NODE_LENGTH = 8, NODE_ELEMENT_INDEX = 16, NODE_FIXED = 48, NODE_BYTES = 72,
    FIELD_MEM = 8, FIELD_FLAGS = 24, FIELD_BYTES = 32,
    BYTE_LIST = 4, BIT_LIST = 6, LIST = 8, CONTAINER = 9, VARIABLE = 1,
    EXTRA_DATA_FIELD = 10, TRANSACTIONS_FIELD = 13, GUARD = 32, MAX_BODY = 0x400000
};

static uint64_t get_word(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, sizeof v);
    return v;
}

static void put_word(uint8_t *p, uint64_t v) {
    memcpy(p, &v, sizeof v);
}

static const uint8_t *descriptor(const char *name) {
    const uint8_t *types = BELLATRIX(types);
    for (size_t i = 0; i < get_word(types); ++i) {
        const uint8_t *record = types + 8 + 16 * i;
        if (!strcmp((const char *)(types - get_word(record + 8)), name)) return types - get_word(record);
    }
    return NULL;
}

static const uint8_t *node(const uint8_t *desc, size_t index) {
    return desc + get_word(desc + DESC_NODES) + NODE_BYTES * index;
}

static const uint8_t *field(const uint8_t *desc, const uint8_t *container, size_t index) {
    return desc + get_word(desc + DESC_FIELDS) + FIELD_BYTES * (get_word(container + NODE_ELEMENT_INDEX) + index);
}

static size_t init_container(uint8_t *value, size_t capacity, const uint8_t *desc,
                             size_t index, size_t payload_index, unsigned variable_case) {
    const uint8_t *container = node(desc, index);
    size_t used = get_word(container + NODE_FIXED);
    if (get_word(container) != CONTAINER || used > capacity) return 0;
    memset(value, 0, used);
    for (size_t i = 0; i < get_word(container + NODE_LENGTH); ++i) {
        const uint8_t *entry = field(desc, container, i);
        if (!(get_word(entry + FIELD_FLAGS) & VARIABLE)) continue;
        const size_t off = get_word(entry + FIELD_MEM);
        const size_t child = get_word(entry);
        const uint64_t kind = get_word(node(desc, child));
        size_t count = 0, span = 0;
        if (kind == CONTAINER) {
            span = init_container(value + used, capacity - used, desc, child, payload_index, variable_case);
            if (!span) return 0;
            count = 1;
        } else if (index == payload_index && i == EXTRA_DATA_FIELD && variable_case == 1) {
            if (kind != BYTE_LIST || capacity - used < 8) return 0;
            count = 1;
            span = 8;
            memset(value + used, 0, span);
        } else if (index == payload_index && i == TRANSACTIONS_FIELD && variable_case == 2) {
            if (kind != LIST || capacity - used < 16) return 0;
            count = 1;
            span = 16;
            put_word(value + used, span);
            put_word(value + used + 8, 0);
        } else if (kind != BYTE_LIST && kind != BIT_LIST && kind != LIST) {
            return 0;
        }
        put_word(value + off, used);
        put_word(value + off + 8, count);
        used += span;
    }
    put_word(value, used);
    return used;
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

static int invoke(uintptr_t fn, const void *a, const void *b, int args, uint64_t expected, unsigned seed,
                  uint64_t stack_limit) {
    _Alignas(8) uint8_t out[2 * GUARD + 8], baseline[sizeof out];
    const uint8_t paint = seed & 1 ? 0xa5 : 0x5a;
    memset(out, paint, sizeof out);
    memset(baseline, paint, sizeof baseline);
    put_word(baseline + GUARD, expected);
    /* The empty span can use the output pointer. */
    if (!a) a = out + GUARD;
    struct abi_ctx ctx = {
        .fn = fn,
        .arg = {(uintptr_t)a, args == 2 ? (uintptr_t)(out + GUARD) : (uintptr_t)b,
                (uintptr_t)(out + GUARD)},
        .paint = 512,
    };
    int controls = check_controls(&ctx, seed & 1);
#if defined(__x86_64__)
    const uint64_t outgoing_arguments = 48;
#else
    const uint64_t outgoing_arguments = 32;
#endif
    if (controls && !ctx.fault && !ctx.status && ctx.stack <= stack_limit + outgoing_arguments &&
        !memcmp(out, baseline, sizeof out))
        return 1;
    fprintf(stderr, "case %u: status=%llu flag=%llu expected=%llu ABI faults=%#llx stack=%llu controls=%d\n",
            seed, (unsigned long long)ctx.status, (unsigned long long)get_word(out + GUARD),
            (unsigned long long)expected, (unsigned long long)ctx.fault,
            (unsigned long long)ctx.stack, controls);
    return 0;
}

static int call_merge(const void *state, const void *body, unsigned complete, unsigned first, unsigned seed) {
    return invoke((uintptr_t)BELLATRIX(is_merge_transition_complete), state, NULL, 2, complete, seed, 128 + 8) &&
           invoke((uintptr_t)BELLATRIX(is_merge_transition_block), state, body, 3, first, seed, 256 + 16) &&
           invoke((uintptr_t)BELLATRIX(is_execution_enabled), state, body, 3, complete || first, seed, 368 + 24);
}

static int caller_vectors(void) {
    const uint8_t *st_desc = descriptor("BeaconState");
    const uint8_t *bo_desc = descriptor("BeaconBlockBody");
    if (!st_desc || !bo_desc) return 0;
    const size_t st_index = get_word(st_desc + DESC_ROOT), bo_index = get_word(bo_desc + DESC_ROOT);
    const uint8_t *st_node = node(st_desc, st_index), *bo_node = node(bo_desc, bo_index);
    const uint8_t *hdr_ref = field(st_desc, st_node, get_word(st_node + NODE_LENGTH) - 1);
    const uint8_t *pay_ref = field(bo_desc, bo_node, get_word(bo_node + NODE_LENGTH) - 1);
    const size_t hdr_off = get_word(hdr_ref + FIELD_MEM), pay_off = get_word(pay_ref + FIELD_MEM);
    const size_t hdr_index = get_word(hdr_ref), pay_index = get_word(pay_ref);
    const uint8_t *hdr_node = node(st_desc, hdr_index), *pay_node = node(bo_desc, pay_index);
    if (get_word(hdr_node + NODE_LENGTH) != 14 || get_word(pay_node + NODE_LENGTH) != 14) return 0;
    uint8_t *state = malloc(MAX_BODY), *body = malloc(MAX_BODY);
    if (!state || !body) return 0;
    size_t st_size = init_container(state, MAX_BODY, st_desc, st_index, hdr_index, 0);
    size_t bo_size = init_container(body, MAX_BODY, bo_desc, bo_index, pay_index, 0);
    if (!st_size || !bo_size) return 0;
    uint8_t *header = state + get_word(state + hdr_off);
    uint8_t *payload = body + get_word(body + pay_off);
    const size_t header_size = get_word(header), payload_size = get_word(payload);
    uint8_t old_header[1024], old_payload[1024];
    if (header_size > sizeof old_header || payload_size > sizeof old_payload) return 0;
    memcpy(old_header, header, header_size);
    memcpy(old_payload, payload, payload_size);
    unsigned step = 0;
    if (!call_merge(state, body, 0, 0, step++)) return 0;
    for (size_t i = 0; i < 14; ++i) {
        if (i == EXTRA_DATA_FIELD) continue;
        const size_t hd = get_word(field(st_desc, hdr_node, i) + FIELD_MEM);
        const size_t py = get_word(field(bo_desc, pay_node, i) + FIELD_MEM);
        const size_t widths[] = {32, 20, 32, 32, 256, 32, 8, 8, 8, 8, 0, 32, 32, 32};
        for (size_t z = 0; z < 2; ++z) {
            size_t h = hd + (z ? widths[i] - 1 : 0);
            header[h] = 0x80;
            if (!call_merge(state, body, 1, 0, step++)) return 0;
            header[h] = 0;
            if (i == TRANSACTIONS_FIELD) continue;
            size_t p = py + (z ? widths[i] - 1 : 0);
            payload[p] = 0x81;
            if (!call_merge(state, body, 0, 1, step++)) return 0;
            header[h] = 0x80;
            if (!call_merge(state, body, 1, 0, step++)) return 0;
            header[h] = payload[p] = 0;
        }
    }
    const size_t pad = get_word(field(st_desc, hdr_node, 5) + FIELD_MEM) + 32;
    header[pad] = payload[pad] = 0xff;
    if (!call_merge(state, body, 0, 0, step++)) return 0;
    header[pad] = payload[pad] = 0;
    if (memcmp(header, old_header, header_size) || memcmp(payload, old_payload, payload_size)) return 0;
    for (unsigned v = 1; v <= 2; ++v) {
        if (!init_container(body, MAX_BODY, bo_desc, bo_index, pay_index, v)) return 0;
        if (!call_merge(state, body, 0, 1, step++)) return 0;
    }
    if (!init_container(state, MAX_BODY, st_desc, st_index, hdr_index, 1)) return 0;
    if (!call_merge(state, body, 1, 0, step++)) return 0;
    free(state);
    free(body);
    printf("%u Bellatrix complete/block/enabled cases passed\n", step);
    return 1;
}

#if defined(_WIN32)
static int writable(uint8_t *data, size_t size) {
    DWORD previous;
    return VirtualProtect(data, size, PAGE_READWRITE, &previous) != 0;
}

static int read_only(uint8_t *data, size_t size) {
    DWORD previous;
    return VirtualProtect(data, size, PAGE_READONLY, &previous) != 0;
}
#else
static int writable(uint8_t *data, size_t size) {
    return mprotect(data, size, PROT_READ | PROT_WRITE) == 0;
}

static int read_only(uint8_t *data, size_t size) {
    return mprotect(data, size, PROT_READ) == 0;
}
#endif

static int mapped_vectors(const char *path) {
    uint8_t bytes[128];
    FILE *fp = fopen(path, "rb");
    if (!fp) return 0;
    size_t size = fread(bytes, 1, sizeof bytes, fp);
    int complete = feof(fp) && !ferror(fp);
    fclose(fp);
    if (!complete || !size) return 0;
#if defined(_WIN32)
    SYSTEM_INFO sys;
    GetSystemInfo(&sys);
    const size_t page = sys.dwPageSize;
    void *code = VirtualAlloc(NULL, page, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
    uint8_t *data = VirtualAlloc(NULL, 3 * page, MEM_COMMIT | MEM_RESERVE, PAGE_NOACCESS);
    if (!code || !data) return 0;
    memcpy(code, bytes, size);
    DWORD previous;
    if (!VirtualProtect(code, page, PAGE_EXECUTE_READ, &previous) ||
        !FlushInstructionCache(GetCurrentProcess(), code, size)) return 0;
#else
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    void *code = mmap(NULL, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *data = mmap(NULL, 3 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED || data == MAP_FAILED) return 0;
    memcpy(code, bytes, size);
    __builtin___clear_cache(code, (char *)code + size);
    if (mprotect(code, page, PROT_READ | PROT_EXEC)) return 0;
#endif
    const size_t lengths[] = {0, 1, 7, 8, 9, 15, 16, 31, 32, 33, 64, 404, 511, 512, 513, 4096};
#if defined(__x86_64__)
    const uint64_t stack_limit = 8;
#else
    const uint64_t stack_limit = 0;
#endif
    unsigned step = 0;
    for (size_t i = 0; i < sizeof lengths / sizeof lengths[0]; ++i) {
        const size_t n = lengths[i];
        if (n > page) return 0;
        uint8_t *p = data + 2 * page - ((n + 7) & ~(size_t)7);
        for (unsigned permutation = 0; permutation < (n ? 5u : 1u); ++permutation) {
            if (!writable(data + page, page)) return 0;
            memset(data + page, 0xed, page);
            memset(p, 0, n);
            if (permutation == 1) p[0] = 0xff;
            if (permutation == 2) p[n / 2] = 0x80;
            if (permutation == 3) p[n - 1] = 1;
            if (permutation == 4) for (size_t j = 0; j < n; ++j) p[j] = (uint8_t)(j * 127 + 93);
            if (!read_only(data + page, page)) return 0;
            uint64_t count = n;
            if (!invoke((uintptr_t)code, p, &count, 3, !permutation, step++, stack_limit) || count != n) return 0;
        }
    }
    if (!writable(data + page, page)) return 0;
    uint8_t *p = data + page;
    memset(p, 0, 32);
    put_word(p, 32);
    put_word(p + 24, 32);
    if (!read_only(p, page)) return 0;
    if (!invoke((uintptr_t)code, p, p, 3, 0, step++, stack_limit)) return 0;
    if (!invoke((uintptr_t)code, p, p + 24, 3, 0, step++, stack_limit)) return 0;
    uint64_t empty = 0;
    if (!invoke((uintptr_t)code, &empty, &empty, 3, 1, step++, stack_limit)) return 0;
    if (!invoke((uintptr_t)code, NULL, &empty, 3, 1, step++, stack_limit) || empty) return 0;
#if defined(_WIN32)
    VirtualFree(code, 0, MEM_RELEASE);
    VirtualFree(data, 0, MEM_RELEASE);
#else
    munmap(code, page);
    munmap(data, 3 * page);
#endif
    printf("%u mapped all-zero leaf cases passed\n", step);
    return 1;
}

int main(int argc, char **argv) {
    if (argc == 2) return mapped_vectors(argv[1]) ? 0 : 1;
    if (argc != 1) return 2;
    if (caller_vectors()) return 0;
    fputs("Bellatrix caller vectors failed\n", stderr);
    return 1;
}
