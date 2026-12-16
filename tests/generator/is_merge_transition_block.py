"""Bellatrix packed execution fields, padding, relocated parts and list lengths."""
import sys


def vectors():
    for side in (0, 1):
        for offset in range(8, 560 if not side else 528):
            if 448 <= offset < 464:
                continue
            padding = 412 <= offset < 416
            yield [0 if side else offset, offset if side else 8, 0, 0, 0, 8*(offset % 4),
                   int(padding if not side else not padding)]
    for header in (0, 8, 412, 559):
        for payload in (0, 8, 415, 527):
            for h_extra in (0, 1, 32):
                for p_extra in (0, 1, 32):
                    for count in (0, 1, 4):
                        complete = header not in (0, 412) or h_extra
                        block = payload not in (0, 415) or p_extra or count
                        yield [header, payload, h_extra, p_extra, count, 24,
                               int(bool(block) and not complete)]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for vector in vectors():
            print(*vector, sep=",", file=out)
