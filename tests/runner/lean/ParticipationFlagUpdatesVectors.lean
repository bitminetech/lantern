import LanternReference.ParticipationFlagUpdates

open Lantern.Reference Lantern.Reference.ParticipationFlagUpdates

private def octet (n j : Nat) := BitVec.ofNat 8 (n / 256^j)
private def pattern (n j : Nat) := UInt8.ofNat (n + 131*j + 19)

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected participation CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1296 then throw (IO.userError "wrong vector count")
  for preset in [Lantern.Models.Preset.mainnet, .minimal] do
    let p := head preset
    let v := validators preset
    let a : Args := ⟨preset,0,0,0,0,0,0,0⟩
    for (row, k) in rows.zipIdx do
      let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
      let [nc, nv, rp, rc, status] := fields | throw (IO.userError s!"fields {k}")
      let start := p+8192
      let m : Memory := fun q =>
        let i := q.toNat
        if i ≥ start+rp then (pattern nc (i-start-rp)).toBitVec
        else if i ≥ p+160 then octet (start+rp+rc) (i-p-160)
        else if i ≥ p+24 then octet nc (i-p-24)
        else if i ≥ p+16 then octet (start+rp) (i-p-16)
        else if i ≥ p then octet start (i-p)
        else if i ≥ v then octet nv (i-v)
        else 0
      if decide (sufficient m a) != (status == 0) then throw (IO.userError s!"capacity {k}")
      let (previous,current) := ref m a
      if previous != Array.ofFn (fun i : Fin nc => pattern nc i.val) ||
          current != Array.replicate nv 0 then throw (IO.userError s!"ETHLIB mismatch at {k}")
  IO.println s!"checked {rows.length} ETHLIB participation flag vectors for both presets"
  return 0
