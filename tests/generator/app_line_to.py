"""All log lengths for both identity field capacities."""
import random
import sys

if __name__ == "__main__":
    rng = random.Random(493238)
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for room in (128, 512):
            for length in range(513):
                print(room, length, rng.randrange(256), rng.getrandbits(64), sep=",", file=out)
