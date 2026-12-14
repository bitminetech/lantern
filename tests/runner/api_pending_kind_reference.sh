#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
vectors=$(mktemp -d "${TMPDIR:-/tmp}/lantern-api-pending-reference.XXXXXX")
trap 'rm -rf "$vectors"' EXIT HUP INT TERM
python3 -I tests/runner/check_ethlib.py
python3 -I tests/generator/api_pending_kind.py "$vectors/vectors.txt"
lake build LanternReference.ApiPendingKind
lake env lean -DwarningAsError=true --run tests/runner/api_pending_kind_reference.lean "$vectors/vectors.txt"
