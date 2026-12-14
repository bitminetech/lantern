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
#ifdef ETH1_CHECK_LX
#define SYMBOL(name) lx_##name
#else
#define SYMBOL(name) name
#endif

#define ETH1_CHECK_LEAF(fork) SYMBOL(lantern_##fork##_node_eth1_check)
#define NODE_RUN SYMBOL(lantern_node_run)
typedef CORE_ABI uint64_t (*eth1_check_leaf)(const void *, void *);
#define DECLARE(fork) CORE_ABI uint64_t ETH1_CHECK_LEAF(fork)(const void *, void *);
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
    NODE_CONFIG = 728, STATE_SLOT = 48, WORK_KIND = 16, WORK_ETH1_CHECK = 40,
    EVENT_RESULT = 72, EVENT_CHECKPOINT = 80, EVENT_INDEX = 120, EVENT_BYTES = 200,
    RESULT_BYTES = 16, STATE_ROOM = 0x330000, RECORD_BYTES = 32
};
#if ETH1_CHECK_MAINNET
enum { INDEX_OFFSET = 0x80120, REQUESTS_OFFSET = 0x29c288, SLOTS_PER_EPOCH = 32 };
static const size_t fixed[] = {0x2901e8, 0x29c258, 0x29c268, 0x29c288,
                               0x29c288, 0x29c2e8, 0x29c4e8, 0x2fd740};
#else
enum { INDEX_OFFSET = 0x1120, REQUESTS_OFFSET = 0x2888, SLOTS_PER_EPOCH = 8 };
static const size_t fixed[] = {0x1be8, 0x2858, 0x2868, 0x2888, 0x2888, 0x28e8, 0x2968, 0x3948};
#endif

static uint64_t get(const uint8_t *p) {
    uint64_t n;
    memcpy(&n, p, sizeof n);
    return n;
}

static void put(uint8_t *p, uint64_t n) {
    memcpy(p, &n, sizeof n);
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

static int check_leaf(eth1_check_leaf leaf, const uint8_t *state, uint64_t index, uint64_t flag,
                      unsigned paint) {
    _Alignas(8) uint8_t area[16 + RESULT_BYTES + 16];
    uint8_t expected[sizeof area];
    memset(area, (int)(0xc0 + paint), sizeof area);
    memcpy(expected, area, sizeof area);
    put(expected + 16, flag);
    put(expected + 24, index);

    struct abi_ctx ctx = {
        .fn = (uintptr_t)leaf, .arg = {(uintptr_t)state, (uintptr_t)(area + 16)}, .paint = 4096
    };
    const int preserved = check_controls(&ctx, paint);
#if defined(__x86_64__)
    /* abi_call also paints its 48-byte argument reserve. */
    const uint64_t stack_limit = 48 + 96;
#else
    const uint64_t stack_limit = 32 + 96;
#endif
    if (!preserved || ctx.status || ctx.fault || ctx.stack > stack_limit ||
        memcmp(area, expected, sizeof area)) {
        fprintf(stderr, "leaf status=%llu ABI=%llu controls=%d stack=%llu got=%llu,%llu\n",
                (unsigned long long)ctx.status, (unsigned long long)ctx.fault, preserved,
                (unsigned long long)ctx.stack, (unsigned long long)get(area + 16),
                (unsigned long long)get(area + 24));
        return 0;
    }
    return 1;
}

static int check_caller(const uint8_t *state, uint64_t index, uint64_t flag) {
    _Alignas(8) uint8_t node[NODE_CONFIG + 128] = {0};
    _Alignas(8) uint8_t action[72] = {0};
    _Alignas(8) uint8_t event[EVENT_BYTES + 16];
    put(node, sizeof node);
    for (size_t f = 0; f < 8; ++f) put(node + NODE_CONFIG + 16 * f, f);
    put(action, sizeof action);
    put(action + WORK_KIND, WORK_ETH1_CHECK);
    memset(event, 0x51, sizeof event);
    put(event, EVENT_BYTES);
    const uint64_t status = NODE_RUN(node, NULL, NULL, action, (void *)state, NULL, NULL,
                                     NULL, NULL, NULL, event);
    if (status || get(event + EVENT_RESULT) || get(event + EVENT_INDEX) != flag ||
        get(event + EVENT_CHECKPOINT) != index) {
        fprintf(stderr, "caller status=%llu event=%llu got=%llu,%llu\n",
                (unsigned long long)status, (unsigned long long)get(event + EVENT_RESULT),
                (unsigned long long)get(event + EVENT_INDEX),
                (unsigned long long)get(event + EVENT_CHECKPOINT));
        return 0;
    }
    for (size_t i = EVENT_BYTES; i < sizeof event; ++i)
        if (event[i] != 0x51) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 2 && argc != 10) return 2;
    const int mapped = argc == 10;
    eth1_check_leaf leaf[] = {
        ETH1_CHECK_LEAF(phase0), ETH1_CHECK_LEAF(altair), ETH1_CHECK_LEAF(bellatrix),
        ETH1_CHECK_LEAF(capella), ETH1_CHECK_LEAF(deneb), ETH1_CHECK_LEAF(electra),
        ETH1_CHECK_LEAF(fulu), ETH1_CHECK_LEAF(gloas)
    };
    const size_t page = page_size(), usable = ((STATE_ROOM + page - 1) / page) * page;
    unsigned char *memory = guarded_region(usable, page);
    unsigned char *witness = malloc(STATE_ROOM);
    FILE *vectors = fopen(argv[1], "rb");
    if (!memory || !witness || !vectors) return 2;
    unsigned char *data = memory + page;
    void *images[8] = {0};
    if (mapped) {
        for (unsigned f = 0; f < 8; ++f) {
            unsigned char *region = guarded_region(page, page);
            if (!region || !protect_data(region + page, page, 1) ||
                !load_body(argv[f + 2], region + page, page)) return 2;
            images[f] = region;
            leaf[f] = (eth1_check_leaf)(uintptr_t)(region + page);
        }
    }
    unsigned count = 0;
    uint8_t record[RECORD_BYTES];
    while (fread(record, sizeof record, 1, vectors) == 1) {
        const uint64_t f = get(record), index = get(record + 8),
                       requests = get(record + 16), flag = get(record + 24);
        if (f >= 8 || flag > 1) return 2;
        const size_t size = fixed[f];
        for (unsigned paint = 0; paint < 2; ++paint) {
            uint8_t *state = paint ? data : data + usable - size;
            /* Only fields read by this leaf and the caller's fork slot are populated.
               The ordinary Node vectors separately exercise full deserialized states. */
            memset(witness, (int)(0x2a + paint), size);
            put(witness, size);
            put(witness + STATE_SLOT, f * SLOTS_PER_EPOCH);
            put(witness + INDEX_OFFSET, index);
            if (f >= 5) put(witness + REQUESTS_OFFSET, requests);
            if (!protect_data(data, usable, 1)) return 2;
            memcpy(state, witness, size);
            if (!protect_data(data, usable, 0)) return 2;
            if (!check_leaf(leaf[f], state, index, flag, paint) ||
                (!mapped && !check_caller(state, index, flag)) || memcmp(state, witness, size)) {
                fprintf(stderr, "fork=%llu case=%u paint=%u\n", (unsigned long long)f, count, paint);
                return 1;
            }
        }
        ++count;
    }
    if (ferror(vectors) || count != 80) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 8 && mapped; ++i) release_region(images[i], 3 * page);
    free(witness);
    release_region(memory, usable + 2 * page);
    printf("%u vectors, two guard placements each%s\n", count, mapped ? " (mapped leaf)" : " (leaf and Node caller)");
    return 0;
}
