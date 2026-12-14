#!/bin/sh
set -eu

action=$1
target=$2
shift 2
cd "$(dirname "$0")/../.."
directory=build/$target
case "$action" in
    bind)
        python3 -I tests/runner/check_node_store_slot_linked.py "$target" \
            --report "$directory/node-store-slot-bindings.json" --bodies "$directory" \
            --placement-proof "$directory/node-store-slot-placement.lean" "$@" ;;
    run)
        vectors=$1
        source_target=${2:-$target}
        if [ "${source_target#*-}" != "${target#*-}" ]; then
            echo "Mapped node slot code and runner must use the same ISA" >&2
            exit 2
        fi
        executable=$directory/app-store-slot
        emulator=
        case "$target:$(uname -m)" in
            windows-*:*) executable=$executable.exe ;;
            linux-x86_64:x86_64|linux-arm64:aarch64|linux-riscv64:riscv64) ;;
            linux-x86_64:*) emulator=qemu-x86_64 ;;
            linux-arm64:*) emulator=qemu-aarch64 ;;
            linux-riscv64:*) emulator=qemu-riscv64 ;;
        esac
        chmod +x "$executable"
        profiles="scalar lx"
        [ "${target#*-}" != riscv64 ] || profiles=scalar
        for preset in mainnet minimal; do
            for profile in $profiles; do
                printf '%s code on %s, %s %s. ' "$source_target" "$target" "$preset" "$profile"
                $emulator "$executable" "$vectors/app-store-slot-$preset.bin" \
                    "build/$source_target/node-store-slot-$preset-$profile.bin"
            done
        done ;;
    *) echo "Expected bind or run" >&2; exit 2 ;;
esac
