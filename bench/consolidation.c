/* Compare linked Fulu scalar images from the consolidation churn binding check. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef uint64_t (*churn)(const void *, const void *, void *, uint64_t *);

static churn load_image(const char *path) {
    FILE *fp = fopen(path,"rb");
    uint64_t size, offsets[3];
    if (!fp || fread(&size,8,1,fp) != 1 || !size || size > 0x10000000 ||
        fread(offsets,8,3,fp) != 3 || offsets[1] >= size) exit(2);
    uint8_t *base = mmap(NULL,size,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (base == MAP_FAILED || fread(base,1,size,fp) != size ||
        fgetc(fp) != EOF || fclose(fp) || mprotect(base,size,PROT_READ|PROT_EXEC)) exit(2);
    __builtin___clear_cache((char *)base,(char *)base+size);
    return (churn)(base + offsets[1]);
}

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t)) exit(2);
    return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec;
}

static int cmp(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    churn impl[2] = {load_image(argv[1]),load_image(argv[2])};
    for (size_t n = 20000; n <= 80000; n *= 4) {
        const size_t fixed = 0x29c4e8, bytes = fixed + n*136, rounds = 2000000/n;
        uint64_t *s = calloc(1,bytes), *scratch = calloc(1,32+8*n), cfg[241] = {0};
        if (!s || !scratch) return 2;
        s[0] = bytes;
        uint64_t *ref = s + 0x80128/8;
        ref[0] = fixed; ref[1] = n; ref[2] = fixed + n*128; ref[3] = n;
        for (size_t i=0; i<n; ++i) {
            uint64_t *v = s + fixed/8 + i*16;
            v[10] = 32000000000ULL;
            v[14] = UINT64_MAX;
            s[ref[2]/8+i] = v[10];
        }
        scratch[0] = 32+8*n;
        cfg[20] = 65536; cfg[22] = 128000000000ULL; cfg[23] = 64000000000ULL;
        double times[2][15];
        for (unsigned i=0; i<16; ++i) {
            for (unsigned j=0; j<2; ++j) {
                unsigned k = (i&1)^j;
                uint64_t start = now(), output = 0;
                for (size_t r=0; r<rounds; ++r)
                    if (impl[k](s,cfg,scratch,&output) != 0 || output != 64000000000ULL) return 1;
                double ns = (double)(now()-start)/rounds;
                if (i) times[k][i-1] = ns;
            }
        }
        for (int k=0; k<2; ++k) {
            qsort(times[k],15,sizeof(double),cmp);
            printf("%zu validators v%d min/median/max %.1f %.1f %.1f ns/call\n",
                   n,k+1,times[k][0],times[k][7],times[k][14]);
        }
        free(scratch); free(s);
    }
    return 0;
}
