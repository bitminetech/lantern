#if defined(__linux__)
#define _GNU_SOURCE
#endif
#if defined(__APPLE__)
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

enum { WORD_BYTES = 8, VIEW_BYTES = 24, SEEN_FIXED = 112 };

struct vector {
    uint64_t extent, index, keys, used, bits, status, output;
};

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
    const uint64_t fields[] = {v->keys, v->used, v->bits};
    if (placement == 2) {
        /* Exercise the actual Seen header with all fields outside the view mapped. */
        uint64_t capacity = (v->bits - v->keys) / 32;
        uint64_t slots = 1;
        while (slots < 2 * capacity) slots <<= 1;
        uint64_t header[] = {v->extent, v->keys, v->used, v->bits, 0, v->bits, 0, v->bits,
                             0, 0, v->index, slots, v->bits, 0};
        _Static_assert(sizeof header == SEEN_FIXED, "Seen fixed header size");
        memcpy(input, header, sizeof header);
        view = input + WORD_BYTES;
        word = output + page / 2;
    } else {
        memcpy(view, fields, sizeof fields);
    }
    if (!protect(input, page, 0, 0)) return 0;
    memset(output, canary, page);
    uint64_t paint = ~v->output;
    memcpy(word, &paint, WORD_BYTES);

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
    if (ctx.status != v->status || ctx.fault != 0 || ctx.stack != call_frame || actual != v->output ||
        memcmp(view, fields, sizeof fields) != 0) {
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
        fputs("usage: seen-key-room VECTORS LINKED_BODY\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < SEEN_FIXED) return 2;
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

    char line[256];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        int consumed = 0;
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64
                            ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.extent, &v.index, &v.keys, &v.used, &v.bits,
                            &v.status, &v.output, &consumed);
        if (fields != 7 || line[consumed] != '\n' || line[consumed + 1] != 0 ||
            v.status != 0 || v.keys > v.bits || v.bits > v.extent ||
            (v.bits - v.keys) / 32 >= (UINT64_C(1) << 31) ||
            v.used > (v.bits - v.keys) / 32) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "Seen key room vector %u at placement %u\n", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 1716 || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u seen-key-room vectors passed at both page edges and in the Seen header\n", count);
    return 0;
}
