#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."

action=$1
target=$2
os=${target%-*}
isa=${target#*-}
build=build/$target
binary=$build/node-find-handle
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
[ "$os" != windows ] || binary=$binary.exe
case $action in
    bind)
        shift 2
        python3 -I tests/runner/check_node_find_handle_linked.py "$build" --target "$target" --all-binaries --write-bodies "$@"
        python3 -I tests/runner/check_app_connection_slot_linked.py "$build" --target "$target" --buffer --write-bodies "$@" ;;
    build)
        out=$build/node-find-handle-work
        mkdir -p "$out"
        clang --target="$triple" $arch -I"platform/$os" -c "tests/runner/abi_$isa.s" -o "$out/abi.o"
        set --
        case $os in
            linux)
                set -- -static -fuse-ld=lld
                [ "$isa" != riscv64 ] || set -- "$@" -Wl,--no-relax ;;
            windows) set -- -static -lkernel32 ;;
        esac
        "$cc" --target="$triple" $arch -std=c11 -O2 -Wall -Wextra -Werror \
            tests/runner/node_find_handle.c "$out/abi.o" "$@" -o "$binary" ;;
    run)
        vectors=$3
        source_target=${4:-$target}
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
        chmod +x "$binary"
        for preset in mainnet minimal; do
            printf '%s testing %s %s ' "$target" "$source_target" "$preset"
            profiles=scalar
            [ "$isa" = riscv64 ] || profiles="scalar lx"
            for profile in $profiles; do
                for kind in node-find-peer node-find-message node-find-stream app-buf-find node-find-opening node-free-responses; do
                    $emulator "$binary" "$vectors" \
                        "build/$source_target/$kind-$preset-$profile.bin" "$kind"
                done
            done
        done ;;
    *) echo "Expected bind, build or run" >&2; exit 2 ;;
esac
