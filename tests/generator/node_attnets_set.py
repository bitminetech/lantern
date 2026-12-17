"""Exercise changes at every bit, same-mask updates and sequence exhaustion."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        full = 2**64 - 1
        for old in (0, full, full // 3, 2 * (full // 3)):
            for delta in (0, full, *(1 << i for i in range(64))):
                for seq in (0, 1, 2**32 - 1, 2**63 - 1, 2**63, full - 2, full - 1, full):
                    new = old ^ delta
                    overflow = new != old and seq == full
                    print(new, old, seq, 4 if overflow else 0, old if overflow else new,
                          seq + int(new != old and not overflow), sep=",", file=out)
