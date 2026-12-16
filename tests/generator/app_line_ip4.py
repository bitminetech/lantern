"""All octet values in each position and every possible truncation boundary."""
import sys


def cases():
    for x in range(256):
        addr = bytes((x, 255-x, (x*41) % 256, (x*59+1) % 256))
        value = int.from_bytes(addr, "little") | ((x*0x01010101) << 32)
        for used in [0, 5, 250, *range(496, 513)]:
            yield used, value, len(".".join(map(str, addr))), x*131 + used


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="ascii", newline="") as out:
        for row in cases():
            print(*row, sep=",", file=out)
