#!/bin/sh
set -eu

case $# in
    0)
        vectors=$(mktemp -d)
        trap 'rm -rf "$vectors"' EXIT
        cd "$(dirname "$0")/../.."
        python3 -I tests/generator/all_zero_vectors.py --directory "$vectors"
        ;;
    1)
        vectors=$1
        case "$vectors" in /*) ;; *) vectors=$PWD/$vectors ;; esac
        cd "$(dirname "$0")/../.."
        ;;
    *) echo "Usage: $0 [vector-directory]" >&2; exit 2 ;;
esac

python3 -I tests/runner/check_ethlib.py --no-packages
lake build LanternReference.AllZero
python3 -I tests/runner/check_ethlib.py
for page in 4096 16384 65536; do
    lake env lean -DwarningAsError=true --run tests/runner/lean/AllZeroVectors.lean "$vectors/vectors-$page.bin"
done
