#!/bin/sh
# Usage: get_builder_bid_limit.sh build|run TARGET
set -eu
cd "$(dirname "$0")/../.."
[ "$#" -eq 2 ]
action=$1
target=$2
os=${target%-*}
isa=${target#*-}
build=build/$target
out=$build/get-builder-bid-limit-work
variants=scalar
[ "$isa" = riscv64 ] || variants="scalar lx"
extension=
[ "$os" != windows ] || extension=.exe

case $action in
    build)
        . ./platform/objects.sh
        case $target in
            linux-x86_64) triple=x86_64-linux-gnu; march=-march=x86-64; cc=clang ;;
            linux-arm64) triple=aarch64-linux-gnu; march=-march=armv8-a; cc=clang ;;
            linux-riscv64) triple=riscv64-linux-gnu; march="-march=rv64gc -mabi=lp64d"; cc=clang ;;
            windows-x86_64) triple=x86_64-w64-windows-gnu; march=-march=x86-64
                cc=/opt/llvm-mingw/bin/x86_64-w64-mingw32-clang ;;
            windows-arm64) triple=aarch64-w64-windows-gnu; march=-march=armv8-a
                cc=/opt/llvm-mingw/bin/aarch64-w64-mingw32-clang ;;
            macos-x86_64) triple=x86_64-apple-macos11; march=; cc=clang ;;
            macos-arm64) triple=arm64-apple-macos11; march=; cc=clang ;;
            *) echo "Unsupported target $target" >&2; exit 2 ;;
        esac
        python3 -I tests/generator/direct/get_builder_bid_limit.py "$out"
        clang --target="$triple" $march -I"platform/$os" -c "tests/runner/abi_$isa.s" -o "$out/abi.o"
        for preset in mainnet minimal; do
            for variant in $variants; do
                suffix= option=
                if [ "$variant" = lx ]; then
                    suffix=-lx
                    option=-DBID_LIMIT_LX
                fi
                binary=$build/get-builder-bid-limit-$preset$suffix$extension
                case $variant in
                    lx) set -- --lx ;;
                    *) set -- ;;
                esac
                python3 -I tests/runner/check_get_builder_bid_limit_linked.py "$target" --preset "$preset" "$@" \
                    --write-entry "$out/get_builder_bid_limit_entry.h"
                "$cc" --target="$triple" $march -std=c11 -O2 -Wall -Wextra -Werror \
                    -I"$out/$preset" -I"$out" $option -c tests/runner/get_builder_bid_limit.c -o "$out/entry.o"
                set -- "$out/entry.o" "$out/abi.o" "$build/liblantern-$preset$suffix.a"
                if [ "$variant" = lx ]; then set -- "$@" "$build/liblantern-$preset.a"; fi
                for dependency in $CRYPTO_OBJECTS; do set -- "$@" "$build/deps/crypto-$dependency.o"; done
                for dependency in ssz snappy libp2p quic discv5 rlp; do set -- "$@" "$build/deps/$dependency.o"; done
                case $os in
                    linux)
                        flags=
                        [ "$isa" != riscv64 ] || flags=-Wl,--no-relax
                        "$cc" --target="$triple" $march -static -fuse-ld=lld $flags "$@" -o "$binary" ;;
                    windows)
                        "$cc" $march -static "$@" -lkernel32 -lshell32 -lws2_32 -lbcrypt -o "$binary" ;;
                    macos)
                        "$cc" --target="$triple" "$@" -o "$binary" ;;
                esac
            done
        done ;;
    run)
        emulator=
        if [ "$os" = linux ]; then
            case "$isa:$(uname -m)" in
                x86_64:x86_64|arm64:aarch64|riscv64:riscv64) ;;
                x86_64:*) emulator=qemu-x86_64 ;;
                arm64:*) emulator=qemu-aarch64 ;;
                riscv64:*) emulator=qemu-riscv64 ;;
            esac
        fi
        for preset in mainnet minimal; do
            for variant in $variants; do
                suffix=
                [ "$variant" != lx ] || suffix=-lx
                binary=$build/get-builder-bid-limit-$preset$suffix$extension
                chmod +x "$binary"
                printf '%s %s %s ' "$target" "$preset" "$variant"
                $emulator "$binary"
            done
        done ;;
    *) echo "Expected build or run" >&2; exit 2 ;;
esac
