#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."

vectors=$(mktemp -d "${TMPDIR:-/tmp}/lantern-node-pending.XXXXXX")
trap 'rm -rf "$vectors"' EXIT
python3 -I tests/generator/node_pending.py --lean "$vectors/ReferenceVectors.lean"
lake build LanternReference.NodePending
lake env lean -DwarningAsError=true --stdin < "$vectors/ReferenceVectors.lean"
printf "%s\n" "Node pending reference vectors: 960 cases passed"
