#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t (*build_bid)(void *, void *, void *);

static build_bid load(const char *path, uintptr_t entry)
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
    return (build_bid)(base + entry);
}

static uint64_t ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

enum { fixed = 2737384, work = 1 << 20, calls = 1024 };
static uint64_t pre[(fixed + 608) / 8], scratch[work / 8], out[31 + 6 * 4096];
static uint64_t expected[31];

static uint64_t run(build_bid fn, int old)
{
    void *a = old ? out : pre, *b = old ? pre : scratch, *c = old ? scratch : out;
    uint64_t start = ns();
    for (int i = 0; i < calls; ++i) {
        scratch[0] = work;
        out[27] = 0;
        pre[9] = i;
        if (fn(a,b,c) || out[22] != (uint64_t)i || out[27] != expected[27])
            abort();
    }
    return ns() - start;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    build_bid f[] = {load(argv[1],strtoull(argv[2],NULL,16)),
                     load(argv[3],strtoull(argv[4],NULL,16))};
    pre[0] = sizeof pre;
    pre[2736728/8] = fixed;
    pre[2736728/8+1] = 1;
    pre[fixed/8] = 608;
    pre[(fixed+448)/8] = 608;
    pre[(fixed+8)/8] = 0x12345678;
    scratch[0] = work;
    if (f[0](out,pre,scratch)) return 3;
    memcpy(expected,out,sizeof expected);
    memset(out,0xa5,sizeof expected);
    scratch[0] = work;
    if (f[1](pre,scratch,out) || memcmp(out,expected,sizeof expected)) return 4;
    for (int i = 0; i < 10; ++i) {
        uint64_t x = run(f[i&1], !(i&1)), y = run(f[1-(i&1)],i&1);
        if (i) printf("%lu %lu\n",i&1 ? y : x,i&1 ? x : y);
    }
    return 0;
}
