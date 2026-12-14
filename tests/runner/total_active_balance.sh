#!/bin/sh
# Link the focused vectors from existing target archives. Generate the header first:
# lake env lean --run tests/generator/total_active_balance.lean VECTOR_DIR/total_active_balance_vectors.h
# Usage: total_active_balance.sh VECTOR_DIR TARGET [TARGET ...]
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
vectors=$(cd "$1" && pwd)
shift
[ "$#" -gt 0 ]
for target do
    os=$(printf '%s' "$target" | cut -d- -f1)
    isa=$(printf '%s' "$target" | cut -d- -f2)
    link_flags=""
    case "$target" in
      linux-x86_64) triple=x86_64-linux-gnu; arch="-march=x86-64"; cc=clang ;;
      linux-arm64) triple=aarch64-linux-gnu; arch="-march=armv8-a"; cc=clang ;;
      linux-riscv64) triple=riscv64-linux-gnu; arch="-march=rv64gc -mabi=lp64d"; cc=clang
        link_flags="-Wl,--image-base=0x80000000,--no-relax -nostartfiles" ;;
      macos-x86_64) triple=x86_64-apple-macos11; arch=""; cc=clang ;;
      macos-arm64) triple=arm64-apple-macos11; arch=""; cc=clang ;;
      windows-x86_64) triple=x86_64-w64-windows-gnu; arch="-march=x86-64"
        cc=/opt/llvm-mingw/bin/x86_64-w64-mingw32-clang ;;
      windows-arm64) triple=aarch64-w64-windows-gnu; arch="-march=armv8-a"
        cc=/opt/llvm-mingw/bin/aarch64-w64-mingw32-clang ;;
      *) echo "Unsupported target $target" >&2; exit 2 ;;
    esac
    build="build/$target"
    out="$vectors/$target"
    mkdir -p "$out"
    clang --target="$triple" $arch -I"platform/$os" -c "tests/runner/abi_$isa.s" -o "$out/abi.o"
    for preset in mainnet minimal; do
        binary="$out/$preset"
        preset_flags=""
        [ "$preset" != minimal ] || preset_flags="-DTOTAL_ACTIVE_MINIMAL"
        clang --target="$triple" $arch $preset_flags -std=c11 -O2 -Wall -Wextra -Werror -ffreestanding \
            -I"$vectors" -c tests/runner/total_active_balance.c \
            -o "$out/$preset.o"
        set -- "$out/$preset.o" "$out/abi.o" "$build/liblantern-$preset.a"
        for dependency in crypto-sha256 crypto-hmac crypto-bls12381 crypto-chacha20 crypto-aes \
                crypto-x25519 crypto-p256 crypto-secp256k1 crypto-sha512 crypto-ed25519 crypto-keccak \
                ssz snappy libp2p quic discv5 rlp; do
            set -- "$@" "$build/deps/$dependency.o"
        done
        case "$os" in
          linux)
            if [ "$isa" = riscv64 ]; then
                # The Sail board requires text in RAM above 2 GiB. The distro's static
                # startup objects use absolute relocations constrained below 2 GiB.
                clang --target="$triple" $arch -x assembler -c - -o "$out/start.o" <<'ASM'
.global _start
.text
_start:
    lla sp, vector_stack_end
    call main
    li a7, 93
    ecall
.bss
.p2align 4
vector_stack:
    .space 65536
vector_stack_end:
ASM
                set -- "$out/start.o" "$@"
            fi
            "$cc" --target="$triple" $arch -static -fuse-ld=lld $link_flags "$@" -o "$binary" \
                -Wl,-Map,"$binary.map"
            case "$isa:$(uname -m)" in
              x86_64:x86_64|arm64:aarch64|riscv64:riscv64) "$binary" ;;
              x86_64:*) qemu-x86_64 "$binary" ;;
              arm64:*) qemu-aarch64 "$binary" ;;
              riscv64:*) qemu-riscv64 "$binary" ;;
            esac
            echo "$target $preset total-active-balance vectors passed"
            ;;
          windows)
            "$cc" $arch -static "$@" -lkernel32 -lshell32 -lws2_32 -lbcrypt -o "$binary.exe" \
                -Wl,-Map,"$binary.map"
            ;;
          macos)
            if [ "$(uname -s)" = Darwin ]; then
                "$cc" --target="$triple" "$@" -o "$binary" -Wl,-map,"$binary.map"
                if [ "$isa" = "$(uname -m)" ] ||
                   { [ "$isa" = x86_64 ] && arch -x86_64 /usr/bin/true 2>/dev/null; }; then
                    "$binary"
                    echo "$target $preset total-active-balance vectors passed"
                else
                    echo "$target $preset linked; execution requires $isa support"
                fi
            else
                # On a Linux cross-build host this image is used for symbol/relocation binding.
                "$cc" --target="$triple" -nostdlib -fuse-ld=lld "$@" -o "$binary" \
                    -Wl,-e,_main,-undefined,dynamic_lookup,-map,"$binary.map"
            fi
            ;;
        esac
    done
done
