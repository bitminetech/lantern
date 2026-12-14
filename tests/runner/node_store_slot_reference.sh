#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    echo "usage: node_store_slot_reference.sh VECTOR_DIRECTORY" >&2
    exit 2
fi
vectors=$1
case "$vectors" in /*) ;; *) vectors=$PWD/$vectors ;; esac
cd "$(dirname "$0")/../.."

python3 -I tests/runner/check_ethlib.py --no-packages
lake build LanternReference.NodeStoreSlot
python3 -I tests/runner/check_ethlib.py
lake env lean -DwarningAsError=true --run tests/runner/node_store_slot.lean \
    "$vectors/app-store-slot-mainnet.bin" "$vectors/app-store-slot-minimal.bin"
