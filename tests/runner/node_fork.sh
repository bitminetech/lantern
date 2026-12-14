#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."

action=$1
target=$2
case $action in
    bind)
        shift 2
        python3 -I tests/runner/check_node_fork_linked.py "$target" \
            --report "build/$target/node-fork-bindings.json" --bodies "build/$target" "$@"
        ;;
    run)
        vectors=$3
        source_target=${4:-$target}
        sh tests/runner/app_fork.sh run "$target" "$vectors" "$source_target" node-fork
        ;;
    *) echo "Expected bind or run" >&2; exit 2 ;;
esac
