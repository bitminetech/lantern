#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t (*insert_builder)(void *, const void *, const void *, const void *, const void *, const void *);

static insert_builder load(const char *path, uintptr_t entry)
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
    return (insert_builder)(base + entry);
}

static uint64_t ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

enum { fixed = 3135296, part = 0x29c4f8 / 8, stop = 0x29d710 / 8,
       stride = 96 / 8, calls = 3 * 32768 };
static uint64_t state[fixed/8 + stride], key[6] = {1,2,3,4,5,6};
static const unsigned char version = 0xb0, recipient[20] = {1,2,3,4,5,6,7};

static uint64_t run(insert_builder fn)
{
    uint64_t *record = state + fixed/8;
    uint64_t start = ns();
    for (uint64_t i = 0; i < calls; ++i) {
        unsigned mode = i % 3;
        uint64_t amount = i + 1, slot = i * 33;
        state[part+1] = (mode == 1);
        state[stop] = mode == 2 ? fixed : sizeof state;
        record[9] = record[11] = 0;
        key[0] = i;
        uint64_t status = fn(state,key,&version,recipient,&amount,&slot);
        if (status != (mode == 2) || state[part+1] != (mode != 2)) abort();
        if (mode == 2) {
            if (record[9] || record[11]) abort();
        } else if (record[0] != i || record[9] != amount ||
                   record[10] != (slot >> 5) || record[11] != UINT64_MAX) abort();
    }
    return ns() - start;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    insert_builder f[] = {load(argv[1],strtoull(argv[2],NULL,16)),
                          load(argv[3],strtoull(argv[4],NULL,16))};
    state[0] = sizeof state;
    state[part] = fixed;
    for (int i = 0; i < 10; ++i) {
        uint64_t x = run(f[i&1]);
        uint64_t y = run(f[1-(i&1)]);
        if (i) printf("%lu %lu\n",i&1 ? y : x,i&1 ? x : y);
    }
    return 0;
}
