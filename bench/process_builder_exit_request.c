#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t (*sweep)(void *, const void *, const void *, void *, void *);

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

enum { fixed = 3135296, builders = 0x29c4f8/8, payments = 0x29c910/8,
       queue = 0x29d710/8, calls = 65536 };
static uint64_t state[fixed/8+256*12+16*5+64], config[241], result, scratch = 8;
static _Alignas(8) unsigned char request[68];

static uint64_t run(sweep fn)
{
    static const uint64_t lengths[] = {1, 16, 64, 256};
    uint64_t start = ns();
    for (uint64_t i = 0; i < calls; ++i) {
        uint64_t count = lengths[(i/4)%4];
        uint64_t key = i%4 == 0 ? 257 : count;
        uint64_t *row = state + fixed/8 + 12*(count-1);
        state[builders+1] = count;
        row[11] = i%4 == 1 ? 7 : UINT64_MAX;
        state[payments+4] = i%4 == 2;
        state[payments+5] = count-1;
        memcpy(request+20, &key, sizeof key);
        result = UINT64_MAX;
        uint64_t expected = i%4 == 3 ? 24 : row[11];
        if (fn(state,request,config,&scratch,&result) || result ||
            row[11] != expected || scratch != 8) abort();
    }
    return ns() - start;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    sweep f[] = {load(argv[1],strtoull(argv[2],NULL,16)),
                 load(argv[3],strtoull(argv[4],NULL,16))};
    state[0] = sizeof state;
    state[6] = 256;
    state[0x2901c0/8] = 1;
    state[builders] = fixed;
    state[queue] = fixed+256*96;
    state[queue+1] = 16;
    config[1312/8] = 16;
    for (unsigned j = 0; j < 256; ++j) state[fixed/8+12*j] = j+1;
    for (int i = 0; i < 10; ++i) {
        uint64_t x = run(f[i&1]);
        uint64_t y = run(f[1-(i&1)]);
        if (i) printf("%lu %lu\n",i&1 ? y : x,i&1 ? x : y);
    }
    return 0;
}
