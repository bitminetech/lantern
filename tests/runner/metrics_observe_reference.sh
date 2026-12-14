#!/bin/sh
set -eu

case $# in
    0)
        work=$(mktemp -d)
        trap 'rm -rf "$work"' EXIT
        vector_file=$work/metrics-observe-vectors.bin
        cd "$(dirname "$0")/../.."
        python3 -I tests/generator/metrics.py observe-vectors "$vector_file"
        ;;
    1)
        vector_file=$1
        case "$vector_file" in /*) ;; *) vector_file=$PWD/$vector_file ;; esac
        cd "$(dirname "$0")/../.."
        ;;
    *) echo "Usage: $0 [vector-file]" >&2; exit 2 ;;
esac

python3 -I tests/runner/check_ethlib.py --no-packages
lake build LanternReference.MetricsObserve
python3 -I tests/runner/check_ethlib.py
lake env lean -DwarningAsError=true --run tests/runner/lean/MetricsObserveVectors.lean "$vector_file"
