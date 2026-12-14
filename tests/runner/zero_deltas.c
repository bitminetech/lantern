#if defined(__linux__)
#define _GNU_SOURCE
#endif
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#endif
#include <stdbool.h>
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
CORE_ABI void abi_call(struct abi_ctx *ctx);

struct vector {
    uint64_t count;
    size_t extent;
    uint64_t status;
};
#include "zero_deltas_vectors.h"

enum access { inaccessible, read_only, read_write, execute_read };

static bool protect(void *base, size_t length, enum access mode) {
#if defined(_WIN32)
    static const DWORD modes[] = { PAGE_NOACCESS, PAGE_READONLY, PAGE_READWRITE, PAGE_EXECUTE_READ };
    DWORD previous;
    return VirtualProtect(base, length, modes[mode], &previous) != 0;
#else
    static const int modes[] = { PROT_NONE, PROT_READ, PROT_READ | PROT_WRITE, PROT_READ | PROT_EXEC };
    return mprotect(base, length, modes[mode]) == 0;
#endif
}

static uint8_t *allocate(size_t length) {
#if defined(_WIN32)
    return VirtualAlloc(NULL, length, MEM_COMMIT | MEM_RESERVE, PAGE_NOACCESS);
#else
    void *base = mmap(NULL, length, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return base == MAP_FAILED ? NULL : base;
#endif
}

static void release(void *base, size_t length) {
#if defined(_WIN32)
    (void)length;
    VirtualFree(base, 0, MEM_RELEASE);
#else
    munmap(base, length);
#endif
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

static bool execute_cases(uint8_t *entry, size_t page, uint8_t *input, uint8_t *output,
                          uint8_t *expected) {
#if defined(__x86_64__)
    const uint64_t stack_limit = 48 + 24;
#else
    const uint64_t stack_limit = 32 + 32;
#endif
    if (!protect(output, page, read_write)) return false;
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        const struct vector *test = &cases[i];
        for (unsigned position = 0; position < 2; ++position) {
            size_t start = position ? page - ((test->extent + 7) & ~(size_t)7) : 0;
            uint8_t *value = output + start;
            uint64_t *count = (uint64_t *)(input + (position ? page - 8 : 0));
            uint64_t extent = test->extent;
            if (!protect(input, page, read_write)) return false;
            for (size_t j = 0; j < page; ++j) {
                input[j] = (uint8_t)(17 * j + i + position);
                output[j] = (uint8_t)(31 * j + i + position);
            }
            *count = test->count;
            if (!protect(input, page, read_only)) return false;
            memcpy(value, &extent, sizeof extent);
            memcpy(expected, output, page);
            if (test->status == 0) {
                uint64_t offset = 24;
                memcpy(expected + start + 8, &offset, sizeof offset);
                memcpy(expected + start + 16, &test->count, sizeof test->count);
                memset(expected + start + 24, 0, 8 * (size_t)test->count);
            }
            struct abi_ctx ctx = {
                .fn = (uintptr_t)entry,
                .arg = {(uintptr_t)count, (uintptr_t)value},
                .paint = 512,
            };
            abi_call(&ctx);
            if (ctx.status != test->status || ctx.fault || ctx.stack > stack_limit ||
                memcmp(expected, output, page) || *count != test->count) {
                fprintf(stderr, "count=%llu extent=%zu position=%u got=%llu want=%llu ABI=%#llx stack=%llu\n",
                        (unsigned long long)test->count, test->extent, position,
                        (unsigned long long)ctx.status, (unsigned long long)test->status,
                        (unsigned long long)ctx.fault, (unsigned long long)ctx.stack);
                return false;
            }
        }
    }
    printf("%zu guarded zero-deltas cases passed\n", 2 * (sizeof cases / sizeof cases[0]));
    return true;
}

/* Execute the exact linked startup arithmetic on every low-bit residue.
 * Two groups also check the values nearest the admitted anchor-size bound. */
static bool execute_scratch_cases(uint8_t *entry) {
    const uint64_t limit = (UINT64_MAX - (UINT64_C(1) << 24)) / 3;
    const uint64_t starts[] = {48, 4096, limit - 15, limit - 7};
    size_t cases_checked = 0;
    for (size_t i = 0; i < sizeof starts / sizeof starts[0]; ++i) {
        for (uint64_t residue = 0; residue < 8; ++residue) {
            const uint64_t anchor = starts[i] + residue;
            const uint64_t raw = 2 * anchor + (UINT64_C(1) << 26);
            const uint64_t expected = 8 * (raw / 8 + (raw % 8 != 0));
            struct abi_ctx ctx = {
                .fn = (uintptr_t)entry, .arg = {anchor}, .paint = 512,
            };
            abi_call(&ctx);
            if (ctx.status != expected || ctx.fault) {
                fprintf(stderr, "anchor=%llu got=%llu want=%llu ABI=%#llx\n",
                        (unsigned long long)anchor, (unsigned long long)ctx.status,
                        (unsigned long long)expected, (unsigned long long)ctx.fault);
                return false;
            }
            ++cases_checked;
        }
    }
    printf("%zu linked app scratch anchor lengths passed\n", cases_checked);
    return true;
}

static bool mapped_vectors(const char *path, bool scratch) {
    size_t page = page_size();
    if (page < 4096 || page > 65536) return false;
    size_t capacity = (65536 + page - 1) / page * page;
    uint8_t *data = allocate(6 * page);
    uint8_t *code = allocate(capacity);
    uint8_t *expected = malloc(page);
    FILE *fp = fopen(path, "rb");
    bool ok = false;
    if (data && code && expected && fp && protect(code, capacity, read_write)) {
        uint64_t entry_offset;
        if (fread(&entry_offset, sizeof entry_offset, 1, fp) == 1) {
            size_t size = fread(code, 1, capacity, fp);
            if (feof(fp) && !ferror(fp) && entry_offset < size) {
#if defined(_WIN32)
                ok = protect(code, capacity, execute_read) &&
                     FlushInstructionCache(GetCurrentProcess(), code, size);
#else
                __builtin___clear_cache((char *)code, (char *)code + size);
                ok = protect(code, capacity, execute_read);
#endif
                ok = ok && (scratch ? execute_scratch_cases(code + entry_offset)
                                     : execute_cases(code + entry_offset, page, data + page,
                                                     data + 4 * page, expected));
            }
        }
    }
    if (fp) fclose(fp);
    if (code) release(code, capacity);
    if (data) release(data, 6 * page);
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    bool scratch = argc == 3 && strcmp(argv[1], "--app-scratch") == 0;
    if (argc != 2 && !scratch) return 2;
    const char *path = argv[scratch ? 2 : 1];
    if (mapped_vectors(path, scratch)) return 0;
    fprintf(stderr, "mapped vectors failed for %s\n", path);
    return 1;
}
