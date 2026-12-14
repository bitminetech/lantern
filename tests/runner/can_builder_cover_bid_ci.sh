#!/bin/sh
# Bind the final binaries, regenerate direct vectors, or replay formal checks.
set -eu
cd "$(dirname "$0")/../.."

case "${1-}" in
    bind)
        [ "$#" -eq 2 ]
        target=$2
        dir=build/$target
        python3 -I tests/runner/check_can_builder_cover_bid_link.py "$dir" --target "$target" \
            --nm "${NM:-llvm-nm}" --certificate "$dir/cover-bid-linked.lean" >"$dir/cover-bid-linked.jsonl"
        ;;
    vectors)
        [ "$#" -eq 2 ]
        for preset in mainnet minimal; do
            mkdir -p "$2/$preset"
            lake env lean --run tests/generator/can_builder_cover_bid.lean "$preset" \
                "$2/$preset/can_builder_cover_bid_vectors.h"
        done
        ;;
    replay)
        shift
        [ "$#" -gt 0 ]
        python3 -I tests/runner/check_proofs.py check --function lantern_can_builder_cover_bid x86_64 arm64 riscv64
        for target do
            lake env lean --tstack=400000 "build/$target/cover-bid-linked.lean"
        done
        ;;
    *)
        echo "Usage: $0 bind TARGET | vectors VECTOR_DIR | replay TARGET [TARGET ...]" >&2
        exit 2
        ;;
esac
