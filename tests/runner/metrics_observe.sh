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
out=$build/metrics-observe-work
variants=scalar
[ "$isa" != riscv64 ] && variants="scalar lx"
suffix=
[ "$os" = windows ] && suffix=.exe

case $action in
    bind)
        python3 -I tests/runner/check_metrics_observe_linked.py "$build" --target "$target" --nm "${1:-llvm-nm}" \
            --bodies "$out/mapped" --report "$build/metrics-observe-bindings.json" \
            --lean "$build/metrics-observe-placement.lean"
        python3 -I tests/generator/metrics.py observe-vectors "$build/metrics-observe-vectors.bin" ;;
    build)
        mkdir -p "$out"
        clang --target="$triple" $arch -I"platform/$os" -c "tests/runner/abi_$isa.s" -o "$out/abi.o"
        for variant in $variants; do
            option= variant_suffix=
            if [ "$variant" = lx ]; then option=-DMETRICS_OBSERVE_LX; variant_suffix=-lx; fi
            "$cc" --target="$triple" $arch -std=c11 -O2 -Wall -Wextra -Werror $option \
                -c tests/runner/metrics_observe.c -o "$out/entry.o"
            for preset in mainnet minimal; do
                archive=$build/liblantern-$preset$variant_suffix.a
                binary=$out/$preset-$variant$suffix
                set -- "$out/entry.o" "$out/abi.o" "$archive"
                if [ "$variant" = lx ]; then set -- "$@" "$build/liblantern-$preset.a"; fi
                for dependency in $CRYPTO_OBJECTS; do set -- "$@" "$build/deps/crypto-$dependency.o"; done
                for dependency in ssz snappy libp2p quic discv5 rlp; do
                    set -- "$@" "$build/deps/$dependency.o"
                done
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
    run|mapped)
        vectors=${1:-$build/metrics-observe-vectors.bin}
        source_target=$target
        if [ "$action" = mapped ]; then source_target=${2:-$target}; bodies=${3:-$out/mapped}; fi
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
                binary=$out/$preset-$variant$suffix
                # Downloaded CI artifacts lose their executable bits.
                if [ "$os" = linux ] && [ ! -x "$binary" ]; then chmod u+x "$binary"; fi
                printf '%s %s %s %s ' "$action" "$source_target" "$preset" "$variant"
                if [ "$action" = mapped ]; then
                    file="$bodies/$source_target-$preset-$variant"
                    $emulator "$binary" "$vectors" "$file.map" "$file.text" "$file.rodata"
                else
                    $emulator "$binary" "$vectors"
                fi
            done
        done ;;
    *) echo "Expected bind, build, run, or mapped" >&2; exit 2 ;;
esac
