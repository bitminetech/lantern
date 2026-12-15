#!/usr/bin/env bash
set -e
docker run --rm -v "$PWD:/src" lantern-build sh -e tests/runner/ci_bind.sh "$1"
