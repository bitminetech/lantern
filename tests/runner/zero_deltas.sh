#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."

[ "$#" -eq 2 ] || exit 2
action=$1
target=$2
os=$(printf '%s' "$target" | cut -d- -f1)
isa=$(printf '%s' "$target" | cut -d- -f2)
cc=clang
case $target in
    linux-x86_64) triple=x86_64-linux-gnu; arch=-march=x86-64 ;;
    linux-arm64) triple=aarch64-linux-gnu; arch=-march=armv8-a ;;
    linux-riscv64) triple=riscv64-linux-gnu; arch="-march=rv64gc -mabi=lp64d" ;;
    windows-x86_64) triple=x86_64-w64-windows-gnu; arch=-march=x86-64
        cc=/opt/llvm-mingw/bin/x86_64-w64-mingw32-clang ;;
    windows-arm64) triple=aarch64-w64-windows-gnu; arch=-march=armv8-a
        cc=/opt/llvm-mingw/bin/aarch64-w64-mingw32-clang ;;
    macos-x86_64) triple=x86_64-apple-macos11; arch= ;;
    macos-arm64) triple=arm64-apple-macos11; arch= ;;
    *) echo "Unsupported target $target" >&2; exit 2 ;;
esac
build=build/$target
work=$build/zero-deltas-work
binary=$build/zero-deltas
[ "$os" != windows ] || binary=$binary.exe
case $action in
    build)
        mkdir -p "$work"
        python3 -I tests/generator/zero_deltas_vectors.py > "$work/zero_deltas_vectors.h"
        clang --target="$triple" $arch -I"platform/$os" -c "tests/runner/abi_$isa.s" -o "$work/abi.o"
        set -- --target="$triple" $arch -std=c11 -O2 -Wall -Wextra -Werror -I"$work"
        case $os in
            linux) set -- "$@" -static -fuse-ld=lld ;;
            windows) set -- "$@" -static ;;
        esac
        "$cc" "$@" tests/runner/zero_deltas.c "$work/abi.o" -o "$binary"
        ;;
    run)
        chmod +x "$binary"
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
            $emulator "$binary" "$build/zero-deltas-$preset.bin"
            $emulator "$binary" --app-scratch "$build/app-scratch-$preset.bin"
        done
        ;;
    *) echo "Expected build or run" >&2; exit 2 ;;
esac
