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
    EXTRA_DATA_FIELD = 10, TRANSACTIONS_FIELD = 13, GUARD = 32, MAX_BODY = 0x400000,
    RED_ZONE = 2 * GUARD + 8, CALLER_METADATA = 7 * 8,
    SHARED_SPANS = 404 + 32 + 64, HEADER_SPANS = SHARED_SPANS + 32,
    LEAF_METADATA = 5 * 8, LEAF_COUNT = 80, CALLER_COUNT = 79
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

static int invoke(uintptr_t fn, const void *a, const void *b, int args,
                  const uint8_t before[RED_ZONE], const uint8_t expected[RED_ZONE],
                  unsigned seed, uint64_t stack_limit) {
    _Alignas(8) uint8_t out[RED_ZONE];
    memcpy(out, before, sizeof out);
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
        !memcmp(out, expected, sizeof out))
        return 1;
    fprintf(stderr, "case %u: status=%llu flag=%llu expected=%llu ABI faults=%#llx stack=%llu controls=%d\n",
            seed, (unsigned long long)ctx.status, (unsigned long long)get_word(out + GUARD),
            (unsigned long long)get_word(expected + GUARD), (unsigned long long)ctx.fault,
            (unsigned long long)ctx.stack, controls);
    return 0;
}

static int call_merge(const void *state, const void *body, const uint8_t *record, unsigned seed) {
    uint8_t before[RED_ZONE], expected[RED_ZONE];
    memset(before, seed & 1 ? 0xa5 : 0x5a, sizeof before);
    memcpy(expected, before, sizeof expected);
    put_word(expected + GUARD, get_word(record + 8));
    if (!invoke((uintptr_t)BELLATRIX(is_merge_transition_complete), state, NULL, 2,
                before, expected, seed, 128 + 8)) return 0;
    put_word(expected + GUARD, get_word(record + 16));
    if (!invoke((uintptr_t)BELLATRIX(is_merge_transition_block), state, body, 3,
                before, expected, seed, 256 + 16)) return 0;
    put_word(expected + GUARD, get_word(record + 24));
    return invoke((uintptr_t)BELLATRIX(is_execution_enabled), state, body, 3,
                  before, expected, seed, 368 + 24);
}

static void copy_spans(uint8_t *value, const uint8_t *desc, const uint8_t *container,
                       const uint8_t *bytes) {
    const size_t starts[] = {0, 6, 11};
    const size_t widths[] = {404, 32, 64};
    for (size_t i = 0; i < 3; ++i) {
        const size_t offset = get_word(field(desc, container, starts[i]) + FIELD_MEM);
        memcpy(value + offset, bytes, widths[i]);
        bytes += widths[i];
    }
}

static int caller_vectors(FILE *vectors) {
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
    if (!init_container(state, MAX_BODY, st_desc, st_index, hdr_index, 0) ||
        !init_container(body, MAX_BODY, bo_desc, bo_index, pay_index, 0)) return 0;
    unsigned header_case = 0, payload_case = 0;
    for (unsigned step = 0; step < CALLER_COUNT; ++step) {
        uint8_t record[CALLER_METADATA + HEADER_SPANS + SHARED_SPANS];
        if (fread(record, 1, sizeof record, vectors) != sizeof record) return 0;
        const uint64_t pad = get_word(record);
        const uint64_t header_extra = get_word(record + 32);
        const uint64_t payload_extra = get_word(record + 40);
        const uint64_t transactions = get_word(record + 48);
        if (pad > 1 || header_extra > 1 || payload_extra > 1 || transactions > 1 || (payload_extra && transactions)) return 0;
        const unsigned next_header = (unsigned)header_extra;
        const unsigned next_payload = (unsigned)(payload_extra + 2 * transactions);
        if (header_case != next_header &&
            !init_container(state, MAX_BODY, st_desc, st_index, hdr_index, next_header)) return 0;
        if (payload_case != next_payload &&
            !init_container(body, MAX_BODY, bo_desc, bo_index, pay_index, next_payload)) return 0;
        header_case = next_header;
        payload_case = next_payload;
        uint8_t *header = state + get_word(state + hdr_off);
        uint8_t *payload = body + get_word(body + pay_off);
        copy_spans(header, st_desc, hdr_node, record + CALLER_METADATA);
        copy_spans(payload, bo_desc, pay_node, record + CALLER_METADATA + HEADER_SPANS);
        const size_t root = get_word(field(st_desc, hdr_node, TRANSACTIONS_FIELD) + FIELD_MEM);
        memcpy(header + root, record + CALLER_METADATA + SHARED_SPANS, 32);
        header[get_word(field(st_desc, hdr_node, 5) + FIELD_MEM) + 32] = pad ? 0xff : 0;
        payload[get_word(field(bo_desc, pay_node, 5) + FIELD_MEM) + 32] = pad ? 0xff : 0;
        uint8_t old_header[1024], old_payload[1024];
        const size_t header_size = get_word(header), payload_size = get_word(payload);
        if (header_size > sizeof old_header || payload_size > sizeof old_payload) return 0;
        memcpy(old_header, header, header_size);
        memcpy(old_payload, payload, payload_size);
        if (!call_merge(state, body, record, step) || memcmp(header, old_header, header_size) ||
            memcmp(payload, old_payload, payload_size)) return 0;
    }
    free(state);
    free(body);
    printf("%u Bellatrix complete/block/enabled cases passed\n", CALLER_COUNT);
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

static int mapped_vectors(const char *path, FILE *vectors, size_t page) {
    if (fseek(vectors, CALLER_COUNT * (CALLER_METADATA + HEADER_SPANS + SHARED_SPANS), SEEK_CUR)) return 0;
    uint8_t bytes[128];
    FILE *fp = fopen(path, "rb");
    if (!fp) return 0;
    size_t size = fread(bytes, 1, sizeof bytes, fp);
    int complete = feof(fp) && !ferror(fp);
    fclose(fp);
    if (!complete || !size) return 0;
#if defined(_WIN32)
    void *code = VirtualAlloc(NULL, page, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
    uint8_t *data = VirtualAlloc(NULL, 3 * page, MEM_COMMIT | MEM_RESERVE, PAGE_NOACCESS);
    if (!code || !data) return 0;
    memcpy(code, bytes, size);
    DWORD previous;
    if (!VirtualProtect(code, page, PAGE_EXECUTE_READ, &previous) ||
        !FlushInstructionCache(GetCurrentProcess(), code, size)) return 0;
#else
    void *code = mmap(NULL, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *data = mmap(NULL, 3 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED || data == MAP_FAILED) return 0;
    memcpy(code, bytes, size);
    __builtin___clear_cache(code, (char *)code + size);
    if (mprotect(code, page, PROT_READ | PROT_EXEC)) return 0;
#endif
#if defined(__x86_64__)
    const uint64_t stack_limit = 8;
#else
    const uint64_t stack_limit = 0;
#endif
    const size_t length_slot = page + 8, output_slot = length_slot + 8;
    const size_t image_size = output_slot + RED_ZONE;
    uint8_t *before = malloc(image_size), *after = malloc(image_size);
    if (!before || !after) return 0;
    uint8_t *input = data + page;
    for (unsigned step = 0; step < LEAF_COUNT; ++step) {
        uint8_t record[LEAF_METADATA];
        if (fread(record, 1, sizeof record, vectors) != sizeof record ||
            fread(before, 1, image_size, vectors) != image_size ||
            fread(after, 1, image_size, vectors) != image_size) return 0;
        const uint64_t src = get_word(record), len = get_word(record + 8), out = get_word(record + 16);
        const uint64_t n = get_word(record + 24), status = get_word(record + 32);
        if ((src | len | out) % 8 || out != output_slot + GUARD || status != 0 ||
            (len > page - 8 && len != length_slot) ||
            (src <= page ? n > page - src : n || (src != length_slot && src != out)) ||
            get_word(before + len) != n) return 0;
        if (!writable(input, page)) return 0;
        memcpy(input, before, page);
        if (!read_only(input, page)) return 0;
        uint64_t count = get_word(before + length_slot);
        const void *length = len == length_slot ? (const void *)&count : input + len;
        const void *span = src <= page ? (const void *)(input + src) : src == out ? NULL : &count;
        if (!invoke((uintptr_t)code, span, length, 3, before + output_slot, after + output_slot,
                    step, stack_limit) || count != get_word(after + length_slot) ||
            memcmp(input, after, page)) return 0;
    }
    if (fgetc(vectors) != EOF || ferror(vectors)) return 0;
    free(before);
    free(after);
#if defined(_WIN32)
    VirtualFree(code, 0, MEM_RELEASE);
    VirtualFree(data, 0, MEM_RELEASE);
#else
    munmap(code, page);
    munmap(data, 3 * page);
#endif
    printf("%u mapped all-zero leaf cases passed (%zu-byte pages)\n", LEAF_COUNT, page);
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 2 && argc != 3) {
        fputs("Usage: all-zero-bellatrix VECTOR_DIRECTORY [LEAF_BODY]\n", stderr);
        return 2;
    }
#if defined(_WIN32)
    SYSTEM_INFO sys;
    GetSystemInfo(&sys);
    const size_t page = sys.dwPageSize;
#else
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
#endif
    char path[4096];
    const int used = snprintf(path, sizeof path, "%s/vectors-%zu.bin", argv[1], page);
    if (used < 0 || (size_t)used >= sizeof path) return 2;
    FILE *vectors = fopen(path, "rb");
    if (!vectors) {
        perror(path);
        return 1;
    }
    uint8_t header[32];
    int ok = fread(header, 1, sizeof header, vectors) == sizeof header &&
             !memcmp(header, "LANTALZ1", 8) && get_word(header + 8) == page &&
             get_word(header + 16) == LEAF_COUNT && get_word(header + 24) == CALLER_COUNT;
    if (ok) ok = argc == 3 ? mapped_vectors(argv[2], vectors, page) : caller_vectors(vectors);
    fclose(vectors);
    if (!ok) fputs("Bellatrix all-zero vectors failed\n", stderr);
    return ok ? 0 : 1;
}
