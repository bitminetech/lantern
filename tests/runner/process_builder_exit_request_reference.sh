#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    echo "usage: process_builder_exit_request_reference.sh VECTOR_CSV" >&2
    exit 2
fi
vectors=$1
case "$vectors" in /*) ;; *) vectors=$PWD/$vectors ;; esac
cd "$(dirname "$0")/../.."
python3 -I tests/runner/check_ethlib.py --no-packages
lake build EthLib.Consensus.Transition.BuilderRequests LanternReference.GetIndexForNewBuilder EthLib.Consensus.Transition.Genesis EthLib.Consensus.Transition.Upgrade
python3 -I tests/runner/check_ethlib.py
lake env lean -DwarningAsError=true --run tests/runner/lean/ProcessBuilderExitRequestVectors.lean "$vectors"
