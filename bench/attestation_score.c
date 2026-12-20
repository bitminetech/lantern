#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

struct answer { uint64_t status, value; };
typedef struct answer (*original)(const void *, uint64_t, uint64_t);
typedef uint64_t (*candidate)(const void *, const void *, void *);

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

/* Compare the score leaf in two linked Linux x86-64 images for one fork. */
static uint64_t store[8192];

int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    original old = load(argv[1], strtoull(argv[2], NULL, 16));
    candidate leaf = load(argv[3], strtoull(argv[4], NULL, 16));
    uint64_t selector = atoi(argv[5]) ? 2 : 3;
    const unsigned rounds = 20000;
    for (unsigned test = 0; test < 4; ++test) {
        unsigned count = test ? 128 : 0;
        unsigned blocks = 16;
        unsigned validators = (2224 + 576*blocks)/8;
        memset(store, 0, sizeof store);
        store[0] = 8*validators + 32*count;
        store[264/8] = 2224;
        store[272/8] = blocks;
        store[280/8] = 8*validators;
        store[288/8] = count;
        for (unsigned i = 0; i < blocks; i++) {
            uint64_t *row = store + 2224/8 + 72*i;
            row[0] = i+1;
            row[8] = i;
            row[10] = (uint64_t)i-1;
            row[32] = 2;
            row[33] = UINT64_MAX;
        }
        for (unsigned i = 0; i < count; i++) {
            store[validators+4*i] = 16;
            store[validators+4*i+1] = test == 3 ? 15 : 0;
            store[validators+4*i+2] = 1;
            store[validators+4*i+3] = test == 1 ? 0 : 1;
        }
        uint64_t expect = test < 2 ? 0 : count;
        uint64_t query[] = {0, selector};
        for (unsigned pair = 0; pair < 16; ++pair) {
            uint64_t elapsed[2];
            for (unsigned j = 0; j < 2; ++j) {
                unsigned id = (pair+j)%2;
                uint64_t start = ns();
                if (id) {
                    for (unsigned i = 0; i < rounds; ++i) {
                        uint64_t out = UINT64_MAX;
                        if (leaf(store, query, &out) || out != expect) abort();
                    }
                } else {
                    for (unsigned i = 0; i < rounds; ++i) {
                        struct answer ans = old(store, 0, selector);
                        if (ans.status || ans.value != expect) abort();
                    }
                }
                elapsed[id] = ns()-start;
            }
            if (pair) printf("%u,%lu,%lu\n", test, elapsed[0], elapsed[1]);
        }
    }
    return 0;
}
