"""Both payload topics, all one-byte topics and high-bit cases."""
from itertools import product
from pathlib import Path
import sys


if __name__ == "__main__":
    topics = (*range(256), 256, 511, 512, 513, 1023, 1024, 2**63, 2**64 - 1,
              *(1 << i for i in range(10, 34)))
    statuses = (0, 1, 2, 3, 4, 258, 2**63 + 2, 2**64 - 1)
    with Path(sys.argv[1]).open("w", encoding="ascii", newline="") as out:
        for topic, status, ident in product(topics, statuses, (0, 1, 19, 2**63, 2**64 - 1)):
            print(topic, status, ident, ident, topic | (512 if status == 2 else 0), sep=",", file=out)
