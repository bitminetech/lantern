import LanternReference.VerifyAttestationPayloadStatus

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected attestation payload CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 768 then throw (IO.userError "wrong vector count")
  let top := 2^64-1
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [b, slot, index, verified, status, expected] =>
      let slots := #[0, 1, 2^63, top]
      let tags := #[0, 1, 2, top]
      let flags := #[0, 1, top]
      if b != slots[i/192]! || slot != slots[(i/48)%4]! || index != tags[(i/12)%4]! ||
          verified != flags[(i/4)%3]! || status != tags[i%4]! then
        throw (IO.userError s!"unexpected payload case at {i}")
      let m : Memory := fun p =>
        let n := match p.toNat / 8 with
          | 8 => b
          | 26 => status
          | 34 => verified
          | 35 => slot
          | 36 => index
          | _ => 0
        BitVec.ofNat 8 (n >>> (8 * (p.toNat % 8)))
      if VerifyAttestationPayloadStatus.ref m ⟨.mainnet, 0, 280, 296⟩ != expected ||
          VerifyAttestationPayloadStatus.ref m ⟨.minimal, 0, 280, 296⟩ != expected then
        throw (IO.userError s!"payload mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB attestation payload outcomes on both presets"
  return 0
