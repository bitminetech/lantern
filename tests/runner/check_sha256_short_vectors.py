#!/usr/bin/env python3
"""Generate digest vectors and run the scalar SHA short wrapper on Linux."""

import argparse
from hashlib import sha256
from pathlib import Path
import platform
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LINUX_LANTERN = {
    "x86_64": ("x86_64", ("-march=x86-64",)),
    "arm64": ("aarch64", ("-march=armv8-a",)),
    "riscv64": ("riscv64", ("-march=rv64gc", "-mabi=lp64d", "-Wl,--no-relax")),
}
DEPENDENCIES = (
    "crypto-sha256", "crypto-hmac", "crypto-bls12381", "crypto-chacha20",
    "crypto-aes", "crypto-x25519", "crypto-p256", "crypto-secp256k1",
    "crypto-sha512", "crypto-ed25519", "crypto-keccak", "ssz", "snappy",
    "libp2p", "quic", "discv5", "rlp",
)


def expected_digests(path):
    message = bytes((3 + i * 29) % 256 for i in range(96))
    shared_messages = (n.to_bytes(8, "little") + message[:88] for n in range(97))
    with path.open("w") as header:
        for name, messages in (
            ("separate_length", (message[:n] for n in range(97))),
            ("shared_length", (value[:n] for n, value in enumerate(shared_messages))),
        ):
            print(f"static const unsigned char {name}[97][32] = {{", file=header)
            for value in messages:
                digest = ", ".join(f"0x{byte:02x}" for byte in sha256(value).digest())
                print(f"    {{{digest}}},", file=header)
            print("};", file=header)


def run_vectors(target, preset, build, temp):
    machine, flags = LINUX_LANTERN[target]
    directory = build / f"linux-{target}"
    case = temp / f"{target}-{preset}"
    fork_object = case.with_suffix(".o")
    # Expose the internal wrapper symbol in a temporary copy for direct ABI calls.
    subprocess.run(
        ["llvm-objcopy", "--globalize-symbol=lantern_sha256_short",
         directory / preset / "phase0.o", fork_object],
        check=True,
    )
    subprocess.run(
        ["clang", f"--target={machine}-linux-gnu", *flags, "-static", "-fuse-ld=lld",
         "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-I", temp,
         HERE / "check_sha256_short_vectors.c", fork_object, directory / f"liblantern-{preset}.a",
         *(directory / "deps" / f"{name}.o" for name in DEPENDENCIES), "-o", case],
        check=True,
    )
    emulator = [] if machine == platform.machine() else [f"qemu-{machine}"]
    print(f"linux-{target} {preset}", flush=True)
    subprocess.run([*emulator, case], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isa", action="append", choices=LINUX_LANTERN,
                        help="Linux ISA to test, repeatable. The default tests all three.")
    parser.add_argument("--preset", action="append", choices=("mainnet", "minimal"),
                        help="Preset to test, repeatable. The default tests both.")
    parser.add_argument("--build", type=Path, default=HERE.parents[1] / "build")
    args = parser.parse_args()

    try:
        with TemporaryDirectory(prefix="lantern-sha256-short-") as temporary:
            temp = Path(temporary)
            expected_digests(temp / "sha256_short_vectors.h")
            for target in args.isa or LINUX_LANTERN:
                for preset in args.preset or ("mainnet", "minimal"):
                    run_vectors(target, preset, args.build, temp)
    except (OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
