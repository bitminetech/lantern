import LanternReference.ProduceAttBits

open Lantern.Reference Lantern.Models EthLib.Base

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected aggregate CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2557 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [n, mask, bit, fill, base, step, status, expected] =>
      let sizes : Array (Nat × Nat) := #[(0,0),(2048,0),(1,237)]
      if status != Status.OK || n > 8 || mask ≥ 2^n ||
         (i < 1024 && (n != 3 || mask != 5 || bit != i || fill != i%256 || base != 2047 || step != 1)) ||
         (i ≥ 1024 && (2^n-1+mask != (i-1024)/3 || bit != mask*7%1024 || fill != 165 ||
                      (base,step) != sizes[(i-1024)%3]!)) then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let x := p.toNat
        let j := x / 504
        let d := x % 504
        let byte (v : Nat) := BitVec.ofNat 8 (v >>> (8*(x%8)))
        if x ≥ 4224 then byte n
        else if x ≥ 4096 then BitVec.ofNat 8 fill
        else if d/8 = 17 then byte ((base+j*step)%2049)
        else if d/8 = 16 then byte j
        else if d = bit/8 && !mask.testBit j then BitVec.ofNat 8 (fill ^^^ (1 <<< (bit%8)))
        else BitVec.ofNat 8 fill
      for preset in [Preset.mainnet, Preset.minimal] do
        if ProduceAttBits.ref m ⟨preset, 0, 4096, 4224, 4232, n⟩ != expected then
          throw (IO.userError s!"ETHLIB attestation length mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB attestation length vectors for both presets"
  return 0
