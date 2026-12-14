#!/usr/bin/env python3
"""Check every App log prefix reservation site."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_app_line_clear_linked as common


def check_target(directory, target, nm="llvm-nm", bodies=False):
    return common.check_target(directory, target, nm, bodies, common.START)


if __name__ == "__main__":
    common.main(common.START)
