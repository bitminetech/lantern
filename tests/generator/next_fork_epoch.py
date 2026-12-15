"""Compute the least strictly later scheduled epoch for each build fork."""
import random
import sys


def cases():
    rng = random.Random(76431)
    far = 2**64 - 1
    for case in range(512):
        epoch = (0, 1, 42, 1000, 2**63 - 1, far - 1, far, rng.randrange(far))[case % 8]
        choices = [0, 1, epoch, min(epoch + 1, far), max(epoch - 1, 0), 2**63, far - 1, far]
        forks = [rng.choice(choices + [rng.randrange(far)]) for _ in range(7)]
        count = (0, 1, 2, 31, 32, 33, far, rng.randrange(33))[(case // 8) % 8]
        blobs = [rng.choice(choices + [rng.randrange(far)]) for _ in range(min(32, count))]
        if case % 3 == 0:
            forks.sort()
            blobs.sort()
        answers = []
        for level in range(8):
            epochs = forks[:level]
            if level >= 6:
                epochs.extend(b for b in blobs if b >= forks[5])
            answers.append(min((e for e in epochs if e > epoch), default=far))
        yield [epoch, count, *forks, *blobs, *answers]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in cases():
            print(*vector, sep=",", file=out)
