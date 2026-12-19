#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t (*sweep)(void *, const void *, const void *, const void *);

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

enum { fixed = 0x2fd740, count = 64, calls = 131072 };
static uint64_t state[(fixed+146*count)/8], key[6] = {37}, cred[4], amount;
static const unsigned refs[] = {0x80128/8, 0x80138/8, 0x290148/8,
                                0x290158/8, 0x2901e8/8, 0x29c288/8};
static const unsigned stride[] = {128, 8, 1, 1, 8};

static uint64_t run(sweep fn)
{
    uint64_t start = ns();
    for (unsigned i = 0; i < calls; ++i) {
        unsigned n = (i%4 == 0) ? count : (i%count);
        for (unsigned j = 0; j < 5; ++j) state[refs[j]+1] = n;
        cred[0] = i%2 ? 2 : 1;
        amount = i%4 == 1 ? 81000000000ULL : 32000000000ULL;
        if (fn(state,key,cred,&amount) != (n == count)) abort();
        unsigned next = n + (n != count);
        for (unsigned j = 0; j < 5; ++j)
            if (state[refs[j]+1] != next) abort();
        if (n != count && (state[fixed/8+16*n] != key[0] ||
            state[fixed/8+16*count+n] != amount)) abort();
    }
    return ns() - start;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    sweep f[] = {load(argv[1],strtoull(argv[2],NULL,16)),
                 load(argv[3],strtoull(argv[4],NULL,16))};
    state[0] = sizeof state;
    state[refs[0]] = fixed;
    for (unsigned j = 0; j < 5; ++j)
        state[refs[j+1]] = state[refs[j]] + stride[j]*count;
    if (state[refs[5]] != sizeof state) abort();
    for (int i = 0; i < 10; ++i) {
        uint64_t x = run(f[i&1]);
        uint64_t y = run(f[1-(i&1)]);
        if (i) printf("%lu %lu\n",i&1 ? y : x,i&1 ? x : y);
    }
    return 0;
}
