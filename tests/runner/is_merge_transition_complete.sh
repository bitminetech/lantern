#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."

action=$1
target=$2
[ "$#" -eq 2 ] || exit 2
os=${target%-*}
isa=${target#*-}
out=build/$target/merge-transition-complete
mkdir -p "$out"
case "$target" in
    linux-x86_64) triple=x86_64-linux-gnu; arch=-march=x86-64; cc=clang ;;
    linux-arm64) triple=aarch64-linux-gnu; arch=-march=armv8-a; cc=clang ;;
    linux-riscv64) triple=riscv64-linux-gnu; arch="-march=rv64gc -mabi=lp64d"; cc=clang ;;
    windows-x86_64) triple=x86_64-w64-windows-gnu; arch=-march=x86-64
        cc=/opt/llvm-mingw/bin/x86_64-w64-mingw32-clang ;;
    windows-arm64) triple=aarch64-w64-windows-gnu; arch=-march=armv8-a
        cc=/opt/llvm-mingw/bin/aarch64-w64-mingw32-clang ;;
    macos-x86_64) triple=x86_64-apple-macos11; arch=; cc=clang ;;
    macos-arm64) triple=arm64-apple-macos11; arch=; cc=clang ;;
    *) exit 2 ;;
esac

bin=$out/run
[ "$os" != windows ] || bin=$out/run.exe
case "$action" in
    build)
        clang --target="$triple" $arch -I"platform/$os" -c "tests/runner/abi_$isa.s" -o "$out/abi.o"
        flags=
        case "$os" in
            linux) flags="-static -fuse-ld=lld" ;;
            windows) flags=-static ;;
        esac
        "$cc" --target="$triple" $arch $flags -O2 -std=c11 -Wall -Wextra -Werror \
            tests/runner/is_merge_transition_complete.c "$out/abi.o" -o "$bin" ;;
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
        # Downloaded CI artifacts lose their executable bits.
        if [ "$os" = linux ] && [ ! -x "$bin" ]; then chmod u+x "$bin"; fi
        input=${MERGE_COMPLETE_FIXTURES:-$out/vectors.txt}
        spans=${MERGE_COMPLETE_BODIES:-$out}
        for preset in mainnet minimal; do
            for image in "$spans"/merge-complete-*-"$isa"-"$preset"-*.bin; do
                $emulator "$bin" "$preset" "$input" "$image"
            done
        done ;;
    *) exit 2 ;;
esac
