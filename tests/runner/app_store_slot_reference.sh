#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."

case $# in
    0)
        vectors=$(mktemp -d)
        trap 'rm -rf "$vectors"' EXIT
        python3 -I tests/generator/app_store_slot.py "$vectors" ;;
    1) vectors=$1 ;;
    *) echo "Usage: $0 [vector-directory]" >&2; exit 2 ;;
esac

python3 -I tests/runner/check_ethlib.py --no-packages
lake build LanternReference.AppStoreSlot
python3 -I tests/runner/check_ethlib.py
lake env lean -DwarningAsError=true --run tests/runner/app_store_slot.lean \
    "$vectors/app-store-slot-mainnet.bin" "$vectors/app-store-slot-minimal.bin"
