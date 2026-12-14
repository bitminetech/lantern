#!/usr/bin/env python3
"""Emit Lean checks for the exact ETH1 vector bytes consumed by the native runner."""

import argparse
import struct
from pathlib import Path

FORKS = ("phase0", "altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")
PRESETS = ("mainnet", "minimal")
ROW = struct.Struct("<QQQQ")
HEADER = """import LanternReference.NodeEth1CheckWitness

open Lantern.Reference Lantern.Reference.NodeEth1Check

private def wordByte (n i : Nat) : BitVec 8 := BitVec.ofNat 8 (n / 256^i)

private def vectorMemory (a : Args) (deposit requests : Nat) : Memory := fun address =>
  let o := address.toNat - a.state
  if indexOffset a.preset ≤ o ∧ o < indexOffset a.preset + 8 then
    wordByte deposit (o - indexOffset a.preset)
  else if requestsOffset a.preset ≤ o ∧ o < requestsOffset a.preset + 8 then
    wordByte requests (o - requestsOffset a.preset)
  else sampleMemory a address
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vectors", type=Path)
    parser.add_argument("lean", type=Path)
    args = parser.parse_args()
    data = args.vectors.read_bytes()
    if len(data) != len(FORKS) * 10 * ROW.size:
        parser.error("unexpected ETH1 vector count")
    source = [HEADER]
    seen = set()
    for fork, deposit, requests, expected in ROW.iter_unpack(data):
        if fork >= len(FORKS) or expected > 1 or (fork, deposit, requests) in seen:
            parser.error("invalid or duplicated ETH1 vector")
        seen.add((fork, deposit, requests))
        for preset in PRESETS:
            source.append(
                f"example :\n"
                f"    let a := sampleArgs .{preset} .{FORKS[fork]}\n"
                f"    let m := vectorMemory a {deposit} {requests}\n"
                f"    index m a = {deposit} ∧ requestsStart m a = {requests} ∧\n"
                f"      bridge m a = {expected} := by decide\n"
            )
    if any(sum(row[0] == fork for row in seen) != 10 for fork in range(len(FORKS))):
        parser.error("incomplete ETH1 fork coverage")
    args.lean.write_text("\n".join(source))


if __name__ == "__main__":
    main()
