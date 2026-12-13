#!/bin/sh
# After build and vector generation, run the get_seed ABI harness on each Linux target.
# Set PATH to the pinned Clang installation and qemu-user, as in platform/linux/Dockerfile.
set -eu
cd "$(dirname "$0")/../.."
vectors=${1:-build/seed-evidence}
. ./platform/objects.sh

for isa in x86_64 arm64 riscv64; do
    out=build/linux-$isa
    case $isa in
        x86_64) target=x86_64-linux-gnu; march=-march=x86-64; emulator="" ;;
        arm64) target=aarch64-linux-gnu; march=-march=armv8-a; emulator="qemu-aarch64 -cpu max" ;;
        riscv64) target=riscv64-linux-gnu; march="-march=rv64gc -mabi=lp64d -Wl,--no-relax"
                 emulator=qemu-riscv64 ;;
    esac
    profiles=scalar
    if [ "$isa" != riscv64 ]; then profiles="scalar accelerated"; fi
    for preset in mainnet minimal; do
        for profile in $profiles; do
            sha=sha256
            bls=bls12381
            if [ "$profile" = accelerated ]; then
                sha=sha256x
                if [ "$isa" = x86_64 ]; then bls=bls12381x; fi
            fi
            deps=""
            for source in $CRYPTO_OBJECTS; do
                case $source in
                    sha256) source=$sha ;;
                    bls12381) source=$bls ;;
                esac
                deps="$deps $out/deps/crypto-$source.o"
            done
            for source in ssz snappy libp2p quic discv5 rlp; do
                deps="$deps $out/deps/$source.o"
            done
            executable="$vectors/check-get-seed-$isa-$preset-$profile"
            clang --target="$target" $march -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
                -Iplatform/linux -I"$vectors/$preset" tests/runner/check_get_seed_vectors.c \
                "tests/runner/abi_$isa.s" "$out/liblantern-$preset.a" $deps -o "$executable"
            printf '%s %s %s ' "$isa" "$preset" "$profile"
            $emulator "$executable"
        done
    done
done
