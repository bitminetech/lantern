"""Follow-reach cases around both uint64 multiplications, including both presets."""
from pathlib import Path
import sys

MAX = (1 << 64) - 1


def inputs():
    factors = {0, 1, 2, 3, 14, 16, 2048, MAX}
    for shift in range(1, 64):
        factors.update(((1 << shift) - 1, 1 << shift, (1 << shift) + 1))
    pairs = {(14, 2048), (14, 16)}
    for x in sorted(factors):
        for target in (MAX // 2, MAX):
            last = target // max(1, x)
            for y in (0, 1, 14, last - 1, last, last + 1, MAX):
                if 0 <= y <= MAX:
                    pairs.update(((x, y), (y, x)))
    return sorted(pairs)


def rows():
    for x, y in inputs():
        value = x * y * 2
        status = 4 if value > MAX else 0
        yield f"{x},{y},{status},{0 if status else value}\n"


if __name__ == "__main__":
    Path(sys.argv[1]).write_text("".join(rows()), encoding="ascii")
