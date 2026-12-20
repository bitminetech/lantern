#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t (*sweep)(const void *, const void *);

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

static uint64_t state[600000], body[512];

static uint64_t run(sweep fn, uint64_t expect)
{
    uint64_t start = ns();
    for (unsigned i = 0; i < 500000; i++)
        if (fn(state, body) != expect) abort();
    return ns()-start;
}

/* Mainnet, scalar Linux x86-64. Read the capacity fixture used by the ABI
 * tests and time alternating calls to both linked implementations. */
int main(int argc, char **argv)
{
    if (argc != 7) return 2;
    sweep f[] = {load(argv[1],strtoull(argv[2],NULL,16)),
                 load(argv[3],strtoull(argv[4],NULL,16))};
    unsigned fork = atoi(argv[5]);
    FILE *file = fopen(argv[6], "r");
    if (!file || fork >= 8) return 2;
    for (unsigned k = 0; k < 256; ++k) {
        unsigned long long w[64] = {0};
        for (unsigned j = 0; j < 13+3*w[4]; j++) {
            if (fscanf(file, "%llu", &w[j]) != 1 || w[4] > 16) abort();
            if (fgetc(file) != (j == 12+3*w[4] ? '\n' : ',')) abort();
        }
        if (w[1] != fork || (w[2] != 1 && w[2] != 22)) continue;
        state[0] = w[3];
        body[0] = sizeof body;
        body[33] = w[5];
        body[31] = w[6];
        body[62] = 512;
        for (unsigned j = 0; j < 4; j++) body[66+2*j] = w[7+j];
        body[58] = 1024;
        body[129] = 128;
        body[144] = w[11];
        for (unsigned i = 0; i < w[4]; i++) {
            unsigned long long *z = w+12+3*i;
            if (z[0]+16 > sizeof state || z[1] >= sizeof state-2048) abort();
            state[z[0]/8] = z[1];
            state[z[0]/8+1] = z[2];
            if (fork == 0 && (i == 4 || i == 5)) {
                unsigned pos = z[1]/8;
                if (z[2] > 3) abort();
                for (unsigned j = 0; j < z[2]; j++) {
                    state[pos] = 176+32*j;
                    pos += 22+4*j;
                }
            }
        }
        for (unsigned i = 0; i < 12; i++) {
            uint64_t t[2];
            for (unsigned j = 0; j < 2; j++) {
                unsigned id = (i+j)%2;
                t[id] = run(f[id], w[12+3*w[4]]);
            }
            if (i) printf("%u,%llu,%lu,%lu\n",fork,w[2],t[0],t[1]);
        }
    }
    fclose(file);
    return 0;
}
