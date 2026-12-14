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

struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
};
CORE_ABI void abi_call(struct abi_ctx *);

enum { VIEW_BYTES = 416, STORE_FIXED = 2224, WORD_BYTES = 8, VECTOR_BYTES = 448 };
struct vector {
    uint8_t fork, reference_case, reserved[6];
    uint64_t paint, call_status, output;
    uint8_t input[VIEW_BYTES];
};
_Static_assert(sizeof(struct vector) == VECTOR_BYTES, "vector layout");

static size_t page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO info;
    GetSystemInfo(&info);
    return info.dwPageSize;
#else
    return (size_t)sysconf(_SC_PAGESIZE);
#endif
}

static uint8_t *allocate_guarded(size_t page) {
#if defined(_WIN32)
    return VirtualAlloc(NULL, 3 * page, MEM_RESERVE | MEM_COMMIT, PAGE_NOACCESS);
#else
    void *region = mmap(NULL, 3 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return region == MAP_FAILED ? NULL : region;
#endif
}

static int protect(uint8_t *base, size_t page, int writable, int executable) {
#if defined(_WIN32)
    DWORD previous;
    DWORD mode = executable ? PAGE_EXECUTE_READ : writable ? PAGE_READWRITE : PAGE_READONLY;
    if (!VirtualProtect(base, page, mode, &previous)) return 0;
    return !executable || FlushInstructionCache(GetCurrentProcess(), base, page) != 0;
#else
    int mode = PROT_READ | (writable ? PROT_WRITE : 0) | (executable ? PROT_EXEC : 0);
    if (mprotect(base, page, mode) != 0) return 0;
    if (executable) __builtin___clear_cache((char *)base, (char *)base + page);
    return 1;
#endif
}

static void release(uint8_t *base, size_t page) {
#if defined(_WIN32)
    (void)page;
    VirtualFree(base, 0, MEM_RELEASE);
#else
    munmap(base, 3 * page);
#endif
}

static int check_vector(const struct vector *v, unsigned placement, uint8_t *body,
                        uint8_t *input, uint8_t *output, size_t page) {
    uint8_t *view = placement == 0 ? input : input + page - VIEW_BYTES;
    uint8_t *word = placement == 0 ? output + page - WORD_BYTES : output;
    const uint8_t canary = 0xa7;
    if (!protect(input, page, 1, 0)) return 0;
    if (placement == 2) {
        /* The real App borrows eight bytes into the full Store. Paint the
           other fields, including the three native cache words. */
        uint64_t extent = STORE_FIXED;
        view = input + WORD_BYTES;
        memset(input, 0xb9, STORE_FIXED);
        memcpy(input, &extent, sizeof extent);
        word = output + page / 2;
    }
    memcpy(view, v->input, sizeof v->input);
    if (!protect(input, page, 0, 0)) return 0;
    memset(output, canary, page);
    memcpy(word, &v->paint, WORD_BYTES);

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)view, (uintptr_t)word},
        .paint = 4096,
    };
    abi_call(&ctx);
    uint64_t actual;
    memcpy(&actual, word, WORD_BYTES);
    if (ctx.status != v->call_status || ctx.fault != 0 || ctx.stack != call_frame || actual != v->output ||
        memcmp(view, v->input, sizeof v->input) != 0) {
        fprintf(stderr, "status=%llu output=%llu abi=%llx stack=%llu\n",
                (unsigned long long)ctx.status, (unsigned long long)actual,
                (unsigned long long)ctx.fault, (unsigned long long)ctx.stack);
        return 0;
    }
    for (uint8_t *p = output; p < output + page; ++p)
        if ((p < word || p >= word + WORD_BYTES) && *p != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: app-store-slot VECTORS LINKED_BODY\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < STORE_FIXED) return 2;
    uint8_t *regions[3];
    for (unsigned i = 0; i < 3; ++i) {
        regions[i] = allocate_guarded(page);
        if (!regions[i] || !protect(regions[i] + page, page, 1, 0)) return 2;
    }
    uint8_t *body = regions[0] + page;
    size_t length = fread(body, 1, page, code);
    if (!feof(code) || ferror(code) || length == 0 ||
        !protect(body, page, 0, 1)) return 2;
    fclose(code);

    char magic[8];
    uint32_t count, width;
    if (fread(magic, sizeof magic, 1, vectors) != 1 || memcmp(magic, "APPSLOT1", 8) != 0 ||
        fread(&count, sizeof count, 1, vectors) != 1 || count == 0 ||
        fread(&width, sizeof width, 1, vectors) != 1 || width != VECTOR_BYTES) return 2;
    for (uint32_t i = 0; i < count; ++i) {
        struct vector v;
        if (fread(&v, sizeof v, 1, vectors) != 1 || v.fork >= 8 || v.reference_case >= 3) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "Store slot vector %u at placement %u\n", i, placement);
                return 1;
            }
    }
    if (fgetc(vectors) != EOF || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u Store slot vectors passed at both page edges and in the Store layout\n", count);
    return 0;
}
