#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."

vectors=$1
python3 -I tests/runner/check_ethlib.py
lake build LanternReference.AppFork
lake env lean -DwarningAsError=true --run tests/runner/app_fork_reference.lean "$vectors"
