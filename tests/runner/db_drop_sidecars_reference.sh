#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    echo "usage: db_drop_sidecars_reference.sh VECTOR_CSV" >&2
    exit 2
fi
vectors=$1
case "$vectors" in /*) ;; *) vectors=$PWD/$vectors ;; esac
cd "$(dirname "$0")/../.."
python3 -I tests/runner/check_ethlib.py --no-packages
lake build LanternReference.DbDropSidecars
python3 -I tests/runner/check_ethlib.py
lake env lean -DwarningAsError=true --run tests/runner/lean/DbDropSidecarsVectors.lean "$vectors"
