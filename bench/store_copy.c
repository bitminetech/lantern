#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t (*resize)(const void *, const void *, void *);

static resize load(const char *path, uintptr_t entry)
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
    return (resize)(base + entry);
}

static uint64_t ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

enum { fixed = 2224/8, stride = 576/8, calls = 8192 };
static uint64_t src[fixed+16*stride+128*4], room[2] = {32,160}, result[fixed+32*stride+160*4];

static uint64_t run(resize fn)
{
    uint64_t start = ns();
    for (uint64_t i = 0; i < calls; ++i) {
        if (fn(src,room,result) || result[33] != 2224 || result[35] != 2224+32*576 ||
            result[36] != 160 || result[fixed+16*stride-1] != 31 ||
            result[fixed+32*stride+128*4-1] != 42 ||
            result[fixed+32*stride+159*4+1] != UINT64_MAX) abort();
    }
    return ns() - start;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    resize f[] = {load(argv[1],strtoull(argv[2],NULL,16)),
                 load(argv[3],strtoull(argv[4],NULL,16))};
    src[0] = sizeof src;
    src[33] = 2224;
    src[34] = 16;
    src[35] = 2224+16*576;
    src[36] = 128;
    src[fixed+16*stride-1] = 31;
    src[fixed+16*stride+128*4-1] = 42;
    result[0] = sizeof result;
    for (int i = 0; i < 10; ++i) {
        uint64_t x = run(f[i&1]);
        uint64_t y = run(f[1-(i&1)]);
        if (i) printf("%lu %lu\n",i&1 ? y : x,i&1 ? x : y);
    }
    return 0;
}
