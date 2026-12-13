/*
 * Direct vectors for lantern_merkle_add, using the core ABI checker.
 * Link this runner against a test copy of the Phase0 object with the local
 * helper made visible. The production library keeps the helper local.
 * Arguments are the vector file, the cumulative helper stack bound, and the
 * bytes the ABI harness uses for its own stack arguments.
 */
#include <stdalign.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TREE 1288
#define GUARD 16

struct abi_ctx {
    uint64_t (*fn)(unsigned char *, const unsigned char *);
    uintptr_t args[5];
    uint64_t paint, status, fault, stack, scratch[4], arg5, extra[6];
};
extern void abi_call(struct abi_ctx *);
extern uint64_t lantern_merkle_add(unsigned char *, const unsigned char *);

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    FILE *cases = fopen(argv[1], "rb");
    if (!cases) return 2;
    unsigned long maximum_stack = strtoul(argv[2], NULL, 10);
    unsigned long runner_stack = strtoul(argv[3], NULL, 10);
    alignas(8) unsigned char tree[TREE + 2 * GUARD], leaf[32 + 2 * GUARD];
    unsigned char data[TREE + 32 + TREE], leaf_before[sizeof leaf], guard[GUARD];
    memset(guard, 0xa5, sizeof guard);
    size_t count = 0, length;
    unsigned long used = 0;
    while ((length = fread(data, 1, sizeof data, cases)) == sizeof data) {
        memset(tree, 0xa5, sizeof tree);
        memset(leaf, 0xa5, sizeof leaf);
        memcpy(tree + GUARD, data, TREE);
        memcpy(leaf + GUARD, data + TREE, 32);
        memcpy(leaf_before, leaf, sizeof leaf);
        struct abi_ctx ctx = {
            .fn = lantern_merkle_add,
            .args = {(uintptr_t)(tree + GUARD), (uintptr_t)(leaf + GUARD)},
            .paint = 2048,
        };
        abi_call(&ctx);
        if (ctx.stack < runner_stack) return 2;
        ctx.stack -= runner_stack;
        if (ctx.status || ctx.fault || ctx.stack > maximum_stack ||
            memcmp(tree + GUARD, data + TREE + 32, TREE) ||
            memcmp(leaf, leaf_before, sizeof leaf) ||
            memcmp(tree, guard, GUARD) || memcmp(tree + GUARD + TREE, guard, GUARD)) {
            fprintf(stderr, "case %zu, status %lu, ABI fault %lu, stack %lu\n",
                    count, (unsigned long)ctx.status, (unsigned long)ctx.fault, (unsigned long)ctx.stack);
            return 1;
        }
        if (used < ctx.stack) used = (unsigned long)ctx.stack;
        count++;
    }
    if (length || ferror(cases) || !count) return 2;
    printf("PASS %zu cases; maximum painted stack %lu/%lu bytes\n", count, used, maximum_stack);
    return fclose(cases) != 0;
}
