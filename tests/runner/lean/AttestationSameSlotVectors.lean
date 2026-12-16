import LanternReference.AttestationSameSlot

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected is_attestation_same_slot CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 225 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 9 || v[2]! > 32 || v[3]! > 32 || v.any (· ≥ 2^64) then
      throw (IO.userError s!"invalid input {k}")
    for preset in [Preset.mainnet, .minimal] do
      let a : AttestationSameSlot.Args := ⟨preset,256,0,128⟩
      let n := AttestationSameSlot.period a
      let r0 := 440 + 32 * (v[0]! % n)
      let r1 := 440 + 32 * ((v[0]! + n - 1) % n)
      let byte (r flip : Nat) := BitVec.ofNat 8 (v[4]! + r*37) ^^^ (if r = flip then 128 else 0)
      let m : Memory := fun p =>
        let q := p.toNat
        if 16 ≤ q && q < 48 then byte (q-16) 32
        else if r0 ≤ q && q < r0+32 then byte (q-r0) v[2]!
        else if r1 ≤ q && q < r1+32 then byte (q-r1) v[3]!
        else BitVec.ofNat 8 ((if q < 8 then v[0]! else if q/8 = 38 then v[1]! else 0) >>> (8 * (q%8)))
      let z := if preset == .mainnet then 5 else 7
      let expected := (v[z]!, if v[z]! = 0 then some v[z+1]! else none)
      let actual ← match EthLib.Consensus.isAttestationSameSlot
          (AttestationSameSlot.stateAt preset m a.state) (AttestationSameSlot.dataAt m a) with
        | .ok yes => pure (0, some (if yes then 1 else 0))
        | .error (.slotOutOfRange _ _) => pure (2,none)
        | .error (.arith .overflow) => pure (4,none)
        | _ => throw (IO.userError s!"unexpected ETHLIB error {k}")
      if actual != expected || AttestationSameSlot.ref m a != expected then
        throw (IO.userError s!"same-slot mismatch {k}")
  IO.println s!"checked {rows.length} ETHLIB same-slot vectors for both presets"
  return 0
