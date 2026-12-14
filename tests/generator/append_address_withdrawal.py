"""Withdrawal index boundaries, address bits, mixed patterns and list lengths."""
from pathlib import Path
import sys


if __name__ == "__main__":
    top = (1 << 64) - 1
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as output:
        for i in range(1120):
            number = [0, 1, top-1, top, 1 << (i % 64), top-i, 1 << 63][i % 7]
            validator = (top - i * 1099511628211) & top
            amount = (i * 0x9E3779B97F4A7C15) & top
            print(i, i // 7 % 4, number, validator, amount, 4 if number == top else 0,
                  sep=",", file=output)
