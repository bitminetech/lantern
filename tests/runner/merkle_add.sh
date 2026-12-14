#!/bin/sh
# Run direct Merkle-add vectors on native x86-64 and QEMU ARM64/RISC-V.
# Build the standard Linux libraries first. Run in the pinned Linux build image.
# Usage: tests/runner/merkle_add.sh VECTOR_FILE OUTPUT_DIR
set -eu
if [ "$#" -ne 2 ]; then
    echo "usage: $0 VECTOR_FILE OUTPUT_DIR" >&2
    exit 2
fi
vectors=$(realpath "$1")
mkdir -p "$2"
out=$(realpath "$2")
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"

for isa in x86_64 arm64 riscv64; do
    target="build/linux-$isa"
    case "$isa" in
        x86_64) arch=x86_64; qemu=; flags="-march=x86-64"; bound=864; runner_stack=48 ;;
        arm64) arch=aarch64; qemu=qemu-aarch64; flags="-march=armv8-a"; bound=768; runner_stack=32 ;;
        riscv64) arch=riscv64; qemu=qemu-riscv64; flags="-march=rv64gc -mabi=lp64d -Wl,--no-relax"; bound=832; runner_stack=32 ;;
    esac

    deps=""
    for dep in crypto-sha256 crypto-hmac crypto-bls12381 crypto-chacha20 crypto-aes crypto-x25519 crypto-p256 crypto-secp256k1 crypto-sha512 crypto-ed25519 crypto-keccak ssz snappy libp2p quic discv5 rlp; do
        deps="$deps $target/deps/$dep.o"
    done
    for preset in mainnet minimal; do
        # A test-only visibility change gives C access to the local helper.
        object="$out/phase0-$isa-$preset.o"
        binary="$out/merkle-add-$isa-$preset"
        llvm-objcopy --globalize-symbol=lantern_merkle_add "$target/$preset/phase0.o" "$object"
        clang --target="$arch-linux-gnu" $flags -Iplatform/linux -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
            tests/runner/merkle_add.c "tests/runner/abi_$isa.s" "$object" \
            "$target/liblantern-$preset.a" $deps -o "$binary"
        printf '%s %s ' "$isa" "$preset"
        $qemu "$binary" "$vectors" "$bound" "$runner_stack"
    done
done
