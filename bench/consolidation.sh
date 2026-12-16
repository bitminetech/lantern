#!/bin/sh
# Run inside the Lantern Linux build image. Use trusted bound scalar images only.
set -eu
isa=$1
case "$isa" in
    arm64) triple=aarch64-linux-gnu; march=-march=armv8-a; q=qemu-aarch64 ;;
    x86_64) triple=x86_64-linux-gnu; march=-march=x86-64; q=qemu-x86_64 ;;
    riscv64) triple=riscv64-linux-gnu; march="-march=rv64gc -mabi=lp64d"; q=qemu-riscv64 ;;
    *) exit 2 ;;
esac
if [ "$(uname -m)" = "${triple%%-*}" ]; then q=; fi
out=build/linux-$isa/bench-consolidation
clang --target="$triple" $march -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
    bench/consolidation.c -o "$out"
$q "$out" "$2" "$3"
