#if defined(__linux__)
#define _GNU_SOURCE
#elif defined(__APPLE__)
#define _DARWIN_C_SOURCE
#endif
#include <inttypes.h>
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

struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
};
CORE_ABI void abi_call(struct abi_ctx *);

enum { HISTOGRAM = 112, TABLES = 912 };
struct row {
    uint64_t bounds;
    uint64_t value;
    uint8_t before[HISTOGRAM];
    uint8_t after[HISTOGRAM];
};
_Static_assert(sizeof(struct row) == 240, "vector row layout");

static size_t page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO info;
    GetSystemInfo(&info);
    return info.dwPageSize;
#else
    return (size_t)sysconf(_SC_PAGESIZE);
#endif
}

static uint8_t *reserve(size_t size) {
#if defined(_WIN32)
    return VirtualAlloc(NULL, size, MEM_RESERVE | MEM_COMMIT, PAGE_NOACCESS);
#else
    void *p = mmap(NULL, size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return p == MAP_FAILED ? NULL : p;
#endif
}

static void release(uint8_t *p, size_t size) {
#if defined(_WIN32)
    (void)size;
    VirtualFree(p, 0, MEM_RELEASE);
#else
    munmap(p, size);
#endif
}

enum permission { READ_ONLY, WRITABLE, EXECUTABLE };
static int permit(void *p, size_t n, enum permission access) {
#if defined(_WIN32)
    DWORD old;
    DWORD protection = access == WRITABLE ? PAGE_READWRITE :
                       access == EXECUTABLE ? PAGE_EXECUTE_READ : PAGE_READONLY;
    if (!VirtualProtect(p, n, protection, &old)) return 0;
    if (access == EXECUTABLE) return FlushInstructionCache(GetCurrentProcess(), p, n) != 0;
#else
    int protection = PROT_READ | (access == WRITABLE ? PROT_WRITE : 0) |
                     (access == EXECUTABLE ? PROT_EXEC : 0);
    if (access == EXECUTABLE) __builtin___clear_cache(p, (uint8_t *)p + n);
    if (mprotect(p, n, protection) != 0) return 0;
#endif
    return 1;
}

static int check_controls(struct abi_ctx *ctx, unsigned variant) {
#if defined(__x86_64__)
    uint32_t mxcsr, after_mxcsr;
    uint16_t x87, after_x87;
    __asm__ volatile ("stmxcsr %0\n\tfnstcw %1" : "=m"(mxcsr), "=m"(x87));
    uint32_t before_mxcsr = (mxcsr & ~UINT32_C(0x6000)) | (variant ? 0x4000 : 0x2000);
    uint16_t before_x87 = (uint16_t)((x87 & ~0x0c00) | (variant ? 0x0800 : 0x0400));
    __asm__ volatile ("ldmxcsr %0\n\tfldcw %1" :: "m"(before_mxcsr), "m"(before_x87) : "memory");
    abi_call(ctx);
    __asm__ volatile ("stmxcsr %0\n\tfnstcw %1" : "=m"(after_mxcsr), "=m"(after_x87));
    __asm__ volatile ("ldmxcsr %0\n\tfldcw %1" :: "m"(mxcsr), "m"(x87) : "memory");
    return after_mxcsr == before_mxcsr && after_x87 == before_x87;
#elif defined(__aarch64__)
    uint64_t fpcr, after_fpcr, fpsr, after_fpsr;
    __asm__ volatile ("mrs %0, fpcr\n\tmrs %1, fpsr" : "=r"(fpcr), "=r"(fpsr));
    uint64_t before_fpcr = (fpcr & ~UINT64_C(0xc00000)) | (variant ? 0x800000 : 0x400000);
    uint64_t before_fpsr = variant ? 0x19 : 0x12;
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

/* Preserve the distances between both linked entry points and the read-only
 * bound tables. Copy only the spans validated by check_app_met_obs_linked. */
static uint64_t map_code(const char *path, size_t page, uint8_t **allocation, size_t *length) {
    FILE *file = fopen(path, "rb");
    uint64_t addr[3];
    size_t bytes[3] = {0, 0, TABLES};
    if (!file || fscanf(file, "%" SCNu64 " %" SCNu64 " %" SCNu64 " %zu %zu",
                        addr, addr+1, addr+2, bytes, bytes+1) != 5 || getc(file) != '\n' ||
        !bytes[0] || bytes[0] > 20 || !bytes[1] || bytes[1] > 116) return 0;
    uint64_t base = addr[0];
    for (int i = 1; i < 3; ++i) if (addr[i] < base) base = addr[i];
    base &= ~(uint64_t)(page - 1);
    size_t lo[3], hi[3], extent = 0;
    for (int i = 0; i < 3; ++i) {
        addr[i] -= base;
        if (addr[i] > 64 * 1024 * 1024) return 0;
        lo[i] = addr[i] & ~(page - 1);
        hi[i] = (addr[i] + bytes[i] + page - 1) & ~(page - 1);
        if (extent < hi[i]) extent = hi[i];
    }
    for (int i = 0; i < 2; ++i)
        if (lo[i] < hi[2] && lo[2] < hi[i]) return 0;
    uint8_t *mapped = reserve(extent);
    if (!mapped) return 0;
    *allocation = mapped;
    *length = extent;
    for (int i = 0; i < 3; ++i)
        if (!permit(mapped + lo[i], hi[i] - lo[i], WRITABLE) ||
            fread(mapped + addr[i], 1, bytes[i], file) != bytes[i]) return 0;
    if (getc(file) != EOF || ferror(file) || fclose(file)) return 0;
    for (int i = 0; i < 3; ++i)
        if (!permit(mapped + lo[i], hi[i] - lo[i], i == 2 ? READ_ONLY : EXECUTABLE)) return 0;
    return (uintptr_t)(mapped + addr[0]);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    size_t page = page_size();
    if (page < 4096 || (page & (page - 1))) return 2;
    uint8_t *mapped = NULL;
    size_t length = 0;
    uint64_t entry = map_code(argv[2], page, &mapped, &length);
    FILE *vectors = fopen(argv[1], "rb");
    uint8_t *state_region = reserve(page * 3);
    uint8_t *input_region = reserve(page * 3);
    if (!entry || !vectors || !state_region || !input_region ||
        !permit(state_region + page, page, WRITABLE)) return 2;
    uint8_t *state_page = state_region + page;
    uint64_t *inputs = (uint64_t *)(input_region + 2 * page - 16);
    size_t rows = 0, aliases = 0;
    struct row v;
    size_t n;
    while ((n = fread(&v, 1, sizeof v, vectors)) == sizeof v) {
        if (!permit(input_region + page, page, WRITABLE)) return 2;
        inputs[0] = v.bounds;
        inputs[1] = v.value;
        if (!permit(input_region + page, page, READ_ONLY)) return 2;
        for (unsigned side = 0; side < 2; ++side) {
            unsigned char fill = side ? 0x7a : 0x65;
            uint8_t *state = state_page + (side ? page - HISTOGRAM : 0);
            int alias = side && v.bounds == v.value;
            memset(state_page, fill, page);
            memcpy(state, v.before, HISTOGRAM);
            struct abi_ctx ctx = { .fn = entry,
                .arg = {(uintptr_t)state, (uintptr_t)inputs, (uintptr_t)(inputs + !alias)},
                .paint = 512 };
            /* The shared probe supplies 12 args, including its own stack arguments. */
#if defined(__x86_64__)
            const size_t bound = 48 + 24;
#else
            const size_t bound = 32 + 16;
#endif
            if (!check_controls(&ctx, side) || ctx.status || ctx.fault || ctx.stack > bound ||
                memcmp(state, v.after, HISTOGRAM) || inputs[0] != v.bounds || inputs[1] != v.value) {
                fprintf(stderr, "row=%zu side=%u status=%" PRIu64 " ABI=%" PRIx64 " stack=%" PRIu64 "\n",
                        rows, side, ctx.status, ctx.fault, ctx.stack);
                return 1;
            }
            for (size_t i = 0; i < page; ++i) {
                if ((state_page + i < state || state_page + i >= state + HISTOGRAM) && state_page[i] != fill) {
                    fprintf(stderr, "row=%zu wrote outside the histogram at page offset %zu\n", rows, i);
                    return 1;
                }
            }
            aliases += alias;
        }
        ++rows;
    }
    if (n || !rows || !aliases || ferror(vectors)) return 2;
    fclose(vectors);
    release(state_region, page * 3);
    release(input_region, page * 3);
    if (mapped) release(mapped, length);
    printf("%zu vectors, %zu guarded calls, %zu read-only aliases\n", rows, rows * 2, aliases);
    return 0;
}
