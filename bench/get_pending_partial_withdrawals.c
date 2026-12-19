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

enum { fixed = 3135296, part = 0x80128 / 8, calls = 8192 };
static uint64_t state[fixed/8+16*20], scratch[4+16*6], prior[3+16*6], out[5+16*6];

static uint64_t run(sweep fn)
{
    static const uint64_t lengths[] = {0, 1, 6, 16};
    uint64_t start = ns();
    for (uint64_t i = 0; i < calls; ++i) {
        uint64_t index = i + 99;
        state[part+1] = lengths[i%4];
        state[part+3] = state[part+1];
        state[0x29c2d8/8+1] = state[part+1];
        prior[2] = i % 3;
        uint64_t n = state[part+1] < 8 ? state[part+1] : 8;
        if (fn(state,&index,prior,scratch,out) || out[0] != index+n || out[1] != n ||
            out[4] != n || (n && out[5+(n-1)*6] != index+n-1)) abort();
    }
    return ns() - start;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    sweep f[] = {load(argv[1],strtoull(argv[2],NULL,16)),
                 load(argv[3],strtoull(argv[4],NULL,16))};
    state[0] = sizeof state;
    state[part] = fixed;
    state[part+2] = fixed+16*128;
    state[0x29c2d8/8] = fixed+16*136;
    prior[0] = sizeof prior;
    prior[1] = 24;
    scratch[0] = sizeof scratch;
    for (unsigned j = 0; j < 16; ++j) {
        state[fixed/8+j*16+10] = 32000000000;
        state[fixed/8+j*16+14] = UINT64_MAX;
        state[fixed/8+16*16+j] = 32000000001+j;
        state[fixed/8+16*17+j*3] = j;
        state[fixed/8+16*17+j*3+1] = 8;
    }
    for (int i = 0; i < 10; ++i) {
        uint64_t x = run(f[i&1]);
        uint64_t y = run(f[1-(i&1)]);
        if (i) printf("%lu %lu\n",i&1 ? y : x,i&1 ? x : y);
    }
    return 0;
}
