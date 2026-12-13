#include <stdalign.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "sha256_short_vectors.h"

extern uint64_t lantern_sha256_short(const unsigned char *bytes, const uint64_t *length,
                                     unsigned char *digest);

static int check(const unsigned char *input, const uint64_t *length,
                 const unsigned char expected[32]) {
    const uint64_t n = *length;
    unsigned char saved[96];
    alignas(8) unsigned char guarded[48];
    memcpy(saved, input, n);
    memset(guarded, 0xb5, sizeof guarded);
    if (lantern_sha256_short(input, length, guarded + 8) != 0 ||
        *length != n || memcmp(guarded + 8, expected, 32) || memcmp(saved, input, n)) {
        return 1;
    }
    for (unsigned i = 0; i < 8; ++i) {
        if (guarded[i] != 0xb5 || guarded[40 + i] != 0xb5) {
            return 1;
        }
    }
    return 0;
}

int main(void) {
    alignas(8) unsigned char input[104];
    unsigned char saved[104];
    for (unsigned offset = 0; offset < 8; ++offset) {
        memset(input, 0x4a, sizeof input);
        for (unsigned i = 0; i < 96; ++i) {
            input[offset + i] = (unsigned char)(3 + i * 29);
        }
        memcpy(saved, input, sizeof input);
        for (uint64_t n = 0; n <= 96; ++n) {
            alignas(8) uint64_t length = n;
            if (check(input + offset, &length, separate_length[n]) ||
                memcmp(saved, input, sizeof input)) {
                fprintf(stderr, "SHA-256 vector failed at offset %u, length %llu\n",
                        offset, (unsigned long long)n);
                return 1;
            }
        }
    }

    /* The two input regions may overlap. The digest has its own storage. */
    struct {
        uint64_t length;
        unsigned char suffix[88];
    } shared;
    _Static_assert(sizeof shared == 96, "Unexpected test input layout");
    unsigned char saved_shared[sizeof shared];
    for (unsigned i = 0; i < sizeof shared.suffix; ++i) {
        shared.suffix[i] = (unsigned char)(3 + i * 29);
    }
    for (uint64_t n = 0; n <= 96; ++n) {
        shared.length = n;
        memcpy(saved_shared, &shared, sizeof shared);
        if (check((const unsigned char *)&shared, &shared.length, shared_length[n]) ||
            memcmp(saved_shared, &shared, sizeof shared)) {
            fprintf(stderr, "SHA-256 vector with shared inputs failed at length %llu\n",
                    (unsigned long long)n);
            return 1;
        }
    }
    puts("873 SHA-256 length-pointer vectors passed");
    return 0;
}
