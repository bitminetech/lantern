"""Window boundaries, high bits, pending values and poisoned destinations."""
from pathlib import Path
import sys


if __name__ == "__main__":
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for flight in (*range(65505, 65566), 0, 2**63, 2**64 - 1):
            for pending in (0, 1, 2, 13, 255, 2**32, 2**63, 2**64 - 1):
                for guard in (0, 1, 2**63, 2**64 - 1):
                    for poison in (0, 0xa7, 255):
                        due = pending if flight <= 65536 else 0
                        print(flight, pending, guard, poison, due, flight,
                              pending - due, guard, sep=",", file=out)
