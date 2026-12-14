#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    echo "usage: db_layout_reference.sh VECTOR_CSV" >&2
    exit 2
fi
vector_file=$1
case "$vector_file" in /*) ;; *) vector_file=$PWD/$vector_file ;; esac
cd "$(dirname "$0")/../.."
python3 -I tests/runner/check_ethlib.py --no-packages
lake build LanternReference.DbLayout
python3 -I tests/runner/check_ethlib.py
lake env lean -DwarningAsError=true --run tests/runner/lean/DbLayoutVectors.lean "$vector_file"
