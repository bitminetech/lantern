"""Independent split-and-convert oracle for both dotted address parsers."""
from random import Random
import sys


def vectors():
    rng = Random(7830)
    for value in [b"", b".", b"...", b"1.2.3", b"1..2.3", b".1.2.3.4", b"1.2.3.4.",
                  b"0.0.0.0", b"255.255.255.255", b"127.000.00.1", b"1.2.3.4:80",
                  b"1.2.3.4\x00", b"1.\xff.3.4", b"0000.0.0.0", b"1.2.3.4.5", b"9.8.7.6"]:
        yield value
    for i in range(4):
        for n in range(300):
            octets = [b"1", b"22", b"003", b"254"]
            octets[i] = str(n).encode()
            yield b".".join(octets)
    for n in range(256):
        yield b"10.2" + bytes([n]) + b".3.4"
    for _ in range(576):
        octets = [str(rng.randrange(256)).zfill(rng.randrange(1, 4)) for _ in range(4)]
        yield ".".join(octets).encode()


def oracle(value):
    parts = value.split(b".")
    if len(parts) != 4 or not all(p.isdigit() and len(p) <= 3 and int(p) <= 255 for p in parts):
        return 61, 0
    return 0, int.from_bytes(bytes(map(int, parts)), "little")


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii") as output:
        for text in vectors():
            print(*oracle(text), len(text), *text, sep=",", file=output)
