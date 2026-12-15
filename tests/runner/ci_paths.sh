#!/usr/bin/env bash
set -e
# Expand the exact upload patterns for this runner.
for os in "${@:2}"; do
  {
    echo "$os<<EOF"
    sed "s|^|build/$os-$1/|" "tests/runner/ci_$os.paths"
    echo EOF
  } >> "$GITHUB_OUTPUT"
done
