#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t (*slashings)(void *, const void *, void *, void *);

static slashings load(const char *path, uintptr_t entry)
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
    return (slashings)(base + entry);
}

static uint64_t ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

enum { fixed = 3145728, part = 0x80128/8, count = 4096, calls = 512 };
static uint64_t state[fixed/8+count*17], scratch[262144], config[241], result;

static uint64_t run(slashings fn)
{
    uint64_t start = ns();
    for (uint64_t i = 0; i < calls; ++i) {
        state[state[part+2]/8] = 32000000000;
        if (fn(state,config,scratch,&result) || result ||
            state[state[part+2]/8] != 29000000000 ||
            state[state[part+2]/8+1] != 32000000000) abort();
    }
    return ns() - start;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    slashings f[] = {load(argv[1],strtoull(argv[2],NULL,16)),
                 load(argv[3],strtoull(argv[4],NULL,16))};
    state[0] = sizeof state;
    state[6] = 256;
    state[part] = fixed;
    state[part+1] = state[part+3] = count;
    state[part+2] = fixed+count*128;
    state[0x280148/8] = 4096000000000;
    scratch[0] = sizeof scratch;
    for (unsigned j = 0; j < count; ++j) {
        state[fixed/8+j*16+10] = 32000000000;
        state[fixed/8+j*16+11] = !(j%8);
        state[fixed/8+j*16+14] = UINT64_MAX;
        state[fixed/8+j*16+15] = 4104;
        state[state[part+2]/8+j] = 32000000000;
    }
    for (int i = 0; i < 10; ++i) {
        uint64_t x = run(f[i&1]);
        uint64_t y = run(f[1-(i&1)]);
        if (i) printf("%lu %lu\n",i&1 ? y : x,i&1 ? x : y);
    }
    return 0;
}
