#!/usr/bin/env python3
"""Check RISC-V built objects and archives against registered Lean CodeImages."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import artifact_common as ac  # noqa: E402


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ac.ROOT / "build")
    parser.add_argument("--function", help="check only this registered function")
    args = parser.parse_args(argv)

    report = ac.verify_isa_artifacts("riscv64", build_dir=args.build, only_fn=args.function)
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
