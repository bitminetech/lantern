#!/usr/bin/env python3
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_balance_churn_linked import check_target as bind, main


def check_target(directory, target, nm):
    return bind(directory, target, nm, False, "lantern_get_builder_payment_quorum_threshold")


if __name__ == "__main__":
    main("lantern_get_builder_payment_quorum_threshold")
