"""Committee-count boundaries, live cache keys and undersized S(1)."""
import hashlib
from pathlib import Path
import sys


def vectors():
    for preset, divisor, maximum in ((0, 4096, 64), (1, 32, 4)):
        bound = divisor * maximum
        for active in [0, 1, divisor-1, divisor, divisor+1, 2*divisor-1,
                       2*divisor, 2*divisor+1, 3*divisor, bound-1, bound, bound+1]:
            n = active + (0 if active == 0 else 3)
            need = 1048576 + 24 + n*8
            for mode in range(8):
                epoch = (1 << 64)-1 if mode == 7 else 23
                if mode == 7:
                    active_count = 0
                else:
                    active_count = active
                domain = (1).to_bytes(4, "little")
                seed = hashlib.sha256(domain+epoch.to_bytes(8, "little")+bytes(32)).digest()
                room = (8, need-1, need, need, need+32, need, need, need)[mode]
                small = int(room < need)
                result = 0 if small else max(1, min(maximum, active_count // divisor))
                yield (preset, n, active_count, epoch, mode, room, small, result, *seed)


if __name__ == "__main__":
    Path(sys.argv[1]).write_text("".join(",".join(map(str, row))+"\n" for row in vectors()))
