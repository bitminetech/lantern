#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t (*tick)(uint64_t *, uint64_t *, uint64_t *);

static tick load(const char *path, unsigned long offset)
{
    FILE *file = fopen(path, "rb");
    char *code = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (!file || code == MAP_FAILED || fread(code, 1, 4096, file) <= offset ||
        ferror(file) || mprotect(code, 4096, PROT_READ | PROT_EXEC))
        abort();
    __builtin___clear_cache(code, code + 4096);
    fclose(file);
    return (tick)(code + offset);
}

static uint64_t ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t))
        abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static uint64_t run(tick fn)
{
    uint64_t s[278] = {2224, 0, 100}, gaps[] = {0, 1, 8, 64}, t, v;
    s[52] = 12000;
    s[13] = 7;
    s[18] = 9;
    uint64_t start = ns();
    for (unsigned i = 0; i < 16384; i++) {
        s[1] = 100;
        s[3] = s[8] = 0;
        s[23] = 5;
        t = 100 + 12000 * gaps[i & 3] + 101;
        if (fn(s, &t, &v) || v || s[1] != t || s[3] != ((i & 3) == 3 ? 7 : 0) ||
            s[8] != ((i & 3) == 3 ? 9 : 0) || s[23] != ((i & 3) ? 0 : 5))
            abort();
    }
    return ns() - start;
}

int main(int argc, char **argv)
{
    if (argc != 4) {
        fprintf(stderr, "usage: %s baseline.bin offset candidate.bin\n", argv[0]);
        return 2;
    }
    tick f[] = {load(argv[1], strtoul(argv[2], NULL, 10)), load(argv[3], 0)};
    for (int i = 0; i < 10; i++) {
        uint64_t x = run(f[i & 1]), y = run(f[1 - (i & 1)]);
        if (i)
            printf("%lu %lu\n", i & 1 ? y : x, i & 1 ? x : y);
    }
    return 0;
}
