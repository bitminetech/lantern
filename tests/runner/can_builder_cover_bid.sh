#!/bin/sh
# Usage: can_builder_cover_bid.sh VECTOR_DIR TARGET [TARGET ...]
# Generate VECTOR_DIR/PRESET/can_builder_cover_bid_vectors.h with the Lean vector generator.
set -eu
cd "$(dirname "$0")/../.."
vector_dir=$1
shift
[ "$#" -gt 0 ]
. ./platform/objects.sh

for target do
    os=${target%-*}
    isa=${target#*-}
    case $target in
        linux-x86_64) triple=x86_64-linux-gnu; arch=-march=x86-64; cc=clang ;;
        linux-arm64) triple=aarch64-linux-gnu; arch=-march=armv8-a; cc=clang ;;
        linux-riscv64) triple=riscv64-linux-gnu; arch="-march=rv64gc -mabi=lp64d"; cc=clang ;;
        windows-x86_64) triple=x86_64-w64-windows-gnu; arch=-march=x86-64
            cc=/opt/llvm-mingw/bin/x86_64-w64-mingw32-clang ;;
        windows-arm64) triple=aarch64-w64-windows-gnu; arch=-march=armv8-a
            cc=/opt/llvm-mingw/bin/aarch64-w64-mingw32-clang ;;
        macos-x86_64) triple=x86_64-apple-macos11; arch=; cc=clang ;;
        macos-arm64) triple=arm64-apple-macos11; arch=; cc=clang ;;
        *) echo "Unsupported target $target" >&2; exit 2 ;;
    esac
    build=build/$target
    out=$vector_dir/$target
    mkdir -p "$out"
    clang --target="$triple" $arch -I"platform/$os" -c "tests/runner/abi_$isa.s" -o "$out/abi.o"
    for preset in mainnet minimal; do
        binary=$out/$preset
        "$cc" --target="$triple" $arch -std=c11 -O2 -Wall -Wextra -Werror \
            -I"$vector_dir/$preset" -c tests/runner/can_builder_cover_bid.c -o "$out/$preset.o"
        set -- "$out/$preset.o" "$out/abi.o" "$build/liblantern-$preset.a"
        for dependency in $CRYPTO_OBJECTS; do set -- "$@" "$build/deps/crypto-$dependency.o"; done
        for dependency in ssz snappy libp2p quic discv5 rlp; do set -- "$@" "$build/deps/$dependency.o"; done
        case $os in
            linux)
                flags=
                if [ "$isa" = riscv64 ]; then flags=-Wl,--no-relax; fi
                "$cc" --target="$triple" $arch -static -fuse-ld=lld $flags "$@" -o "$binary"
                printf '%s %s ' "$target" "$preset"
                case "$isa:$(uname -m)" in
                    x86_64:x86_64|arm64:aarch64|riscv64:riscv64) "$binary" ;;
                    x86_64:*) qemu-x86_64 "$binary" ;;
                    arm64:*) qemu-aarch64 "$binary" ;;
                    riscv64:*) qemu-riscv64 "$binary" ;;
                esac ;;
            windows)
                "$cc" $arch -static "$@" -lkernel32 -lshell32 -lws2_32 -lbcrypt -o "$binary.exe"
                if [ "$(uname -o)" = Msys ]; then
                    printf '%s %s ' "$target" "$preset"
                    "$binary.exe"
                fi ;;
            macos)
                "$cc" --target="$triple" "$@" -o "$binary"
                if [ "$isa" = "$(uname -m)" ] ||
                    { [ "$isa" = x86_64 ] && arch -x86_64 /usr/bin/true 2>/dev/null; }; then
                    printf '%s %s ' "$target" "$preset"
                    "$binary"
                fi ;;
        esac
    done
done
