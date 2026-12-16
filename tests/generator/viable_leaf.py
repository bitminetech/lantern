"""Gloas leaf viability across epoch boundaries, missing links and root mismatches."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checkpoint_is import vectors as checkpoints

MAX = 2**64 - 1


def leaf(case, current, stored, realized, pulled):
    n, index, flip, epoch = case[:4]
    slot = case[4 + 3*index]
    words = case[:4+3*n] + [current, stored, realized, pulled]
    for scale, z in [(32, -6), (8, -3)]:
        vote = pulled if slot // scale < current else realized
        status, ancestor = case[z:z+2]
        justified = stored == 0 or vote == stored
        if not justified and vote > MAX - 2:
            status = 4
        justified |= vote + 2 >= current
        answer = justified and (epoch == 0 or flip == 32)
        words.extend([status, ancestor, int(answer and status == 0)])
    return words


def vectors():
    for k, case in enumerate(checkpoints()):
        epoch = case[4 + 3*case[1]] // (8 if k % 2 else 32)
        current = epoch + (k // 2) % 2
        yield leaf(case, current, [0, 1, 5, MAX][k % 4],
                   [0, 5, max(current - 3, 0), MAX][(k // 4) % 4],
                   [MAX - 1, max(current - 2, 0), 0, 5][(k // 16) % 4])
    for flip in (0, 32):
        for epoch in (0, 1):
            for current in (0, 1, 3, 4, 5, MAX):
                for stored in (0, 1, MAX):
                    for vote in (0, 1, 2, MAX - 2, MAX - 1, MAX):
                        # The row at slot 32 has different block epochs across presets.
                        case = [2, 1, flip, epoch, 0, MAX, 0, 32, 0, 1, 0, epoch, 0, 0, 0, 0]
                        yield leaf(case, current, stored, vote, MAX - vote)


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in vectors():
            print(*vector, sep=",", file=out)
