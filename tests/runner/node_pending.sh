#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
. ./platform/objects.sh

action=$1
target=$2
shift 2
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
variants=scalar
[ "$isa" != riscv64 ] && variants="scalar lx"
suffix=
[ "$os" = windows ] && suffix=.exe
case $action in
    build)
        out=$(mktemp -d "${TMPDIR:-/tmp}/lantern-node-pending.XXXXXX")
        trap 'rm -rf "$out"' EXIT HUP INT TERM
        python3 -I tests/generator/node_pending.py --header "$out/pending-vectors.h"
        python3 -I tests/generator/api_pending_kind.py --header "$out/pending-kind-vectors.h"
        clang --target="$triple" $arch -I"platform/$os" -c "tests/runner/abi_$isa.s" -o "$out/abi.o"
        for preset in mainnet minimal; do
            mainnet=0
            [ "$preset" = mainnet ] && mainnet=1
            for variant in $variants; do
                option= variant_suffix=
                if [ "$variant" = lx ]; then option=-DPENDING_LX; variant_suffix=-lx; fi
                archive=$build/liblantern-$preset$variant_suffix.a
                binary=$build/node-pending-$preset$variant_suffix$suffix
                "$cc" --target="$triple" $arch -std=c11 -O2 -Wall -Wextra -Werror \
                    -DPENDING_MAINNET="$mainnet" -I"$out" $option \
                    -c tests/runner/node_pending.c -o "$out/entry.o"
                set -- "$out/entry.o" "$out/abi.o" "$archive"
                if [ "$variant" = lx ]; then set -- "$@" "$build/liblantern-$preset.a"; fi
                for dependency in $CRYPTO_OBJECTS; do set -- "$@" "$build/deps/crypto-$dependency.o"; done
                for dependency in ssz snappy libp2p quic discv5 rlp; do set -- "$@" "$build/deps/$dependency.o"; done
                case $os in
                    linux)
                        flags=
                        [ "$isa" = riscv64 ] && flags=-Wl,--no-relax
                        "$cc" --target="$triple" $arch -static -fuse-ld=lld $flags "$@" -o "$binary" ;;
                    windows) "$cc" $arch -static "$@" -lkernel32 -lshell32 -lws2_32 -lbcrypt -o "$binary" ;;
                    macos) "$cc" --target="$triple" "$@" -o "$binary" ;;
                esac
            done
        done ;;
    run|mapped|pending-kind)
        source_target=$target
        if [ "$action" != run ] && [ "$#" -gt 0 ]; then source_target=$1; fi
        if [ "${source_target#*-}" != "$isa" ]; then
            echo "Mapped leaf ISA differs from runner ISA" >&2
            exit 2
        fi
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
                variant_suffix=
                [ "$variant" = lx ] && variant_suffix=-lx
                printf '%s %s %s ' "$target" "$preset" "$variant"
                binary=$build/node-pending-$preset$variant_suffix$suffix
                chmod +x "$binary"
                if [ "$action" = mapped ]; then
                    set --
                    for fork in phase0 altair bellatrix capella deneb electra fulu gloas; do
                        set -- "$@" "build/$source_target/node-pending-$preset-$fork.bin"
                    done
                    $emulator "$binary" "$@"
                elif [ "$action" = pending-kind ]; then
                    $emulator "$binary" "build/$source_target/api-pending-kind-$preset$variant_suffix.bin"
                else
                    $emulator "$binary"
                fi
            done
        done ;;
    *) echo "Expected build, run, mapped, or pending-kind" >&2; exit 2 ;;
esac
