#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."

case $# in
    0)
        vectors=$(mktemp -d)
        trap 'rm -rf "$vectors"' EXIT
        python3 -I tests/generator/api_builder_status.py "$vectors/api-builder-status.bin"
        file=$vectors/api-builder-status.bin ;;
    1) file=$1 ;;
    *) echo "Usage: $0 [vector-file]" >&2; exit 2 ;;
esac

python3 -I tests/runner/check_ethlib.py --no-packages
lake build LanternReference.ApiBuilderStatus LanternReference.GetPendingBalanceToWithdrawForBuilder
python3 -I tests/runner/check_ethlib.py
lake env lean -DwarningAsError=true --run tests/runner/api_builder_status.lean "$file"
