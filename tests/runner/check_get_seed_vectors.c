/* Run the pinned get_seed vectors with the regular ABI register and stack checker. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern CORE_ABI uint64_t lantern_phase0_get_seed(
    const void *state, const void *epoch, const void *domain_type, void *out);

/* Same layout as the ABI checker context in runner.c. */
struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
};
extern CORE_ABI void abi_call(struct abi_ctx *ctx);

struct seed_vector {
    uint64_t epoch;
    uint8_t domain[4];
    uint64_t status;
    uint8_t digest[32];
};

#include "get_seed_vectors.h"

_Alignas(8) static uint8_t state[STATE_BYTES];
static uint8_t original_state[STATE_BYTES];

static void initialize_state(void) {
    const uint64_t size = STATE_BYTES;
    memcpy(state, &size, sizeof size);
    for (uint32_t i = 0; i < RANDAO_COUNT; ++i)
        for (uint32_t j = 0; j < 32; ++j)
            state[RANDAO_OFFSET + 32 * i + j] = (uint8_t)(97 * i + i / 256 + 29 * j + 19);
    memcpy(original_state, state, sizeof state);
}

int main(void) {
#if defined(__x86_64__)
    const uint64_t bound = 736;
    const uint64_t abi_argument_space = 48;
#elif defined(__aarch64__)
    const uint64_t bound = 640;
    const uint64_t abi_argument_space = 32;
#else
    const uint64_t bound = 736;
    const uint64_t abi_argument_space = 32;
#endif
    initialize_state();
    for (size_t i = 0; i < sizeof vectors / sizeof vectors[0]; ++i) {
        const struct seed_vector *v = &vectors[i];
        uint64_t epoch = v->epoch;
        _Alignas(4) uint8_t domain[4];
        _Alignas(8) uint8_t output[48], expected[48];
        memcpy(domain, v->domain, sizeof domain);
        memset(output, 0xA5, sizeof output);
        memset(expected, 0xA5, sizeof expected);
        memcpy(expected + 8, v->digest, sizeof v->digest);
        struct abi_ctx context = {
            .fn = (uintptr_t)&lantern_phase0_get_seed,
            .arg = {(uintptr_t)state, (uintptr_t)&epoch, (uintptr_t)domain, (uintptr_t)(output + 8)},
            .paint = 4096,
        };
        abi_call(&context);
        if (context.status != v->status || context.fault || context.stack > bound + abi_argument_space ||
            memcmp(output, expected, sizeof output) || epoch != v->epoch ||
            memcmp(domain, v->domain, sizeof domain) || memcmp(state, original_state, sizeof state)) {
            fprintf(stderr, "get_seed vector %zu failed (status=%llu, ABI fault=%#llx, stack=%llu)\n",
                    i, (unsigned long long)context.status, (unsigned long long)context.fault,
                    (unsigned long long)context.stack);
            return 1;
        }
    }
    printf("get_seed: %zu pinned vectors passed\n", sizeof vectors / sizeof vectors[0]);
    return 0;
}
