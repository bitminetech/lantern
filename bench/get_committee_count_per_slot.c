#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t (*sweep)(const void *, const void *, const void *, void *, void *);

static sweep load(const char *path, uintptr_t entry)
{
    FILE *file = fopen(path, "rb");
    Elf64_Ehdr header;
    if (!file || fread(&header, sizeof header, 1, file) != 1 ||
        memcmp(header.e_ident, ELFMAG, SELFMAG) || header.e_ident[EI_CLASS] != ELFCLASS64)
        abort();
    size_t size = 16u << 20;
    unsigned char *base = mmap(NULL, size, PROT_READ | PROT_WRITE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) abort();
    int found = 0;
    for (size_t i = 0; i < header.e_phnum; ++i) {
        Elf64_Phdr p;
        if (fseek(file, header.e_phoff + i * sizeof p, SEEK_SET) ||
            fread(&p, sizeof p, 1, file) != 1) abort();
        if (p.p_type != PT_LOAD) continue;
        if (p.p_vaddr > size || p.p_filesz > size - p.p_vaddr ||
            fseek(file, p.p_offset, SEEK_SET) ||
            fread(base + p.p_vaddr, 1, p.p_filesz, file) != p.p_filesz) abort();
        if ((p.p_flags & PF_X) && entry >= p.p_vaddr && entry < p.p_vaddr + p.p_filesz)
            found = 1;
    }
    fclose(file);
    if (!found || mprotect(base, size, PROT_READ | PROT_EXEC)) abort();
    __builtin___clear_cache((char *)base, (char *)base + size);
    return (sweep)(base + entry);
}

static uint64_t ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

enum { fixed = 0x2fd740, cap = 262200, header = 0x80128/8, stride = 19+cap };
static uint64_t state[fixed/8+16*cap], scratch[131075+cap], cache[3+4*stride+4*2048*19];
static uint64_t epoch = 23, result;
static const unsigned char seed[32] = {165,229,59,118,156,251,18,107,107,172,12,70,255,147,57,89,42,240,58,70,59,56,91,187,158,123,223,147,146,1,147,94};

static uint64_t run(sweep fn, unsigned n, unsigned mode)
{
    unsigned calls = 2000000/(n+512);
    state[header+1] = n;
    cache[3] = mode==2;
    cache[5] = n;
    unsigned want = n<4096 ? 1 : n/4096;
    uint64_t start = ns();
    for (unsigned i = 0; i < calls; ++i) {
        result = 0;
        if (fn(state,&epoch,mode ? cache : NULL,scratch,&result) ||
            result != want) abort();
    }
    return ns()-start;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    sweep f[] = {load(argv[1],strtoull(argv[2],NULL,16)),
                 load(argv[3],strtoull(argv[4],NULL,16))};
    state[0] = sizeof state;
    state[header] = fixed;
    scratch[0] = sizeof scratch;
    cache[0] = sizeof cache;
    cache[1] = cap;
    cache[4] = epoch;
    memcpy(cache+6,seed,sizeof seed);
    for (unsigned j = 0; j < cap; ++j) {
        state[fixed/8+16*j+14] = UINT64_MAX;
        cache[3+19+j] = j;
    }
    unsigned sizes[] = {64,8192,16384,cap};
    for (unsigned k = 0; k < 4; ++k) {
        unsigned n = sizes[k];
        for (unsigned mode = 0; mode < 3; ++mode)
            for (unsigned i = 0; i < 10; ++i) {
                uint64_t x = run(f[i&1],n,mode);
                uint64_t y = run(f[1-(i&1)],n,mode);
                if (i) printf("%u %u %lu %lu\n",n,mode,i&1 ? y : x,i&1 ? x : y);
            }
    }
    return 0;
}
