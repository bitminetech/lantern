"""Enumerate every capacity through both saturation points and high unsigned strides."""
from pathlib import Path
import sys


def rows():
    strides = {88 + 8 * n for n in range(16387)}
    for bit in range(18, 65):
        for delta in (-8, 0, 8):
            stride = (1 << bit) + delta
            if stride < 1 << 64:
                strides.add(stride)
    for stride in sorted(strides):
        room = (stride - 88) // 8
        yield f"{stride},0,{min(room, 128)},{min(room, 16384)}\n"


if __name__ == "__main__":
    Path(sys.argv[1]).write_text("".join(rows()), encoding="ascii")
