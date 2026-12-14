#ifdef LANTERN_KZG_MAPPED
#define _GNU_SOURCE
#include <sys/mman.h>
#endif

#include <stdalign.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint64_t (*hash_fn)(const void *, void *);
#ifdef LANTERN_KZG_MAPPED
#ifdef __riscv
extern uint64_t run_kzg_on_stack(hash_fn, const void *, void *, void *);
#endif

static hash_fn entries[4];
static unsigned char *arena;

static int map_image(const char *path) {
    FILE *image = fopen(path, "rb");
    uint32_t size, offsets[4];
    if (image == NULL || fread(&size, sizeof size, 1, image) != 1 || !size ||
        fread(offsets, sizeof offsets, 1, image) != 1)
        return 0;
    unsigned char *text = mmap((void *)0x80000000, size, PROT_READ | PROT_WRITE,
        MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    arena = mmap((void *)0x90000000, 65536, PROT_READ | PROT_WRITE,
        MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (text == MAP_FAILED || arena == MAP_FAILED) {
        perror("mmap");
        return 0;
    }
    if (fread(text, 1, size, image) != size || fclose(image) != 0 ||
        mprotect(text, size, PROT_READ | PROT_EXEC) != 0)
        return 0;
    for (size_t i = 0; i < sizeof entries / sizeof entries[0]; ++i) {
        if (offsets[i] >= size) return 0;
        entries[i] = (hash_fn)(text + offsets[i]);
    }
    return 1;
}

static uint64_t call_kzg(hash_fn entry, const void *in, void *out) {
#ifdef __riscv
    return run_kzg_on_stack(entry, in, out, arena + 65536);
#else
    return entry(in, out);
#endif
}
#else
#ifdef LANTERN_KZG_LX
#define KZG_ENTRY(fork) lx_lantern_##fork##_kzg_commitment_to_versioned_hash
#else
#define KZG_ENTRY(fork) lantern_##fork##_kzg_commitment_to_versioned_hash
#endif
#define DECLARE(fork) extern uint64_t KZG_ENTRY(fork)(const void *, void *)
DECLARE(deneb);
DECLARE(electra);
DECLARE(fulu);
DECLARE(gloas);

static const hash_fn entries[] = {
    KZG_ENTRY(deneb), KZG_ENTRY(electra), KZG_ENTRY(fulu), KZG_ENTRY(gloas)
};

static uint64_t call_kzg(hash_fn entry, const void *in, void *out) {
    return entry(in, out);
}
#endif

int main(int argc, char **argv) {
#ifdef LANTERN_KZG_MAPPED
    if (argc != 3 || !map_image(argv[2])) return 2;
#else
    if (argc != 2) return 2;
#endif
    FILE *vectors = fopen(argv[1], "rb");
    if (vectors == NULL) return 2;
    unsigned char record[80];
    size_t size;
    unsigned count = 0;
    while ((size = fread(record, 1, sizeof record, vectors)) == sizeof record) {
        for (size_t fork = 0; fork < sizeof entries / sizeof entries[0]; ++fork) {
            for (size_t offset = 0; offset < 8; ++offset) {
                unsigned char initial[72];
#ifdef LANTERN_KZG_MAPPED
                unsigned char *in = arena, *out = arena + 128;
#else
                alignas(8) unsigned char in[72], out[48];
#endif
                memset(in, 0x33, sizeof initial);
                unsigned char *commitment = in + 8 + offset;
                memcpy(commitment, record, 48);
                memcpy(initial, in, sizeof initial);
                memset(out, 0x9d, 48);
                if (call_kzg(entries[fork], commitment, out + 8) != 0 ||
                    memcmp(out + 8, record + 48, 32) || memcmp(in, initial, sizeof initial)) {
                    fprintf(stderr, "KZG result at vector %u, fork %zu, alignment %zu\n",
                            count, fork, offset);
                    return 1;
                }
                for (size_t i = 0; i < 8; ++i) {
                    if (out[i] != 0x9d || out[40 + i] != 0x9d) {
                        fprintf(stderr, "KZG output guard at vector %u\n", count);
                        return 1;
                    }
                }
            }
        }
        ++count;
    }
    if (size || ferror(vectors) || !count) return 2;
    printf("%u KZG vectors at 8 alignments on all 4 forks\n", count);
    return fclose(vectors) != 0;
}
