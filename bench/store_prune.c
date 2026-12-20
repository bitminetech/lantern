#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t (*prune)(void *, void *);

static void *load(const char *path, uintptr_t entry)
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
    return base + entry;
}

static uint64_t ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

/* Keep the complete chain on each call so the workload is repeatable. */
static uint64_t store[2224/8 + 72*256];
static uint64_t scratch[1048600/8 + 256];

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    prune run[2] = {load(argv[1], strtoull(argv[2], NULL, 16)),
                    load(argv[3], strtoull(argv[4], NULL, 16))};
    for (unsigned count = 1; count <= 256; count *= 16) {
        unsigned rounds = 1000000/count;
        scratch[0] = 1048600 + 8*count;
        store[0] = 2224 + 576*count;
        store[72/8] = 1;
        store[264/8] = 2224;
        store[272/8] = count;
        store[280/8] = store[0];
        for (unsigned i = 0; i < count; ++i) {
            uint64_t *row = store + 2224/8 + 72*i;
            row[0] = i+1;
            row[10] = (uint64_t)i-1;
            row[33] = UINT64_MAX;
        }
        for (unsigned pair = 0; pair < 16; ++pair) {
            uint64_t elapsed[2];
            for (unsigned j = 0; j < 2; ++j) {
                unsigned id = (pair+j)%2;
                uint64_t start = ns();
                for (unsigned i = 0; i < rounds; ++i)
                    if (run[id](store, scratch)) abort();
                elapsed[id] = ns()-start;
                if (store[272/8] != count) abort();
            }
            if (pair) printf("%u,%.4f,%.4f\n", count,
                             (double)elapsed[0]/rounds, (double)elapsed[1]/rounds);
        }
    }
    return 0;
}
