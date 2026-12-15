import LanternReference.UpdatePendingPartialWithdrawals

open Lantern.Reference Lantern.Models Lantern.Reference.WithdrawalQueue

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected withdrawal CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [n,drop,seed] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "invalid vector")
    if n > 256 || drop ≥ 2^64 || seed ≥ 2^64 then throw (IO.userError "invalid input")
    for stage in [Variant.mainPartial,.mainPartialG,.smallPartial,.smallPartialG] do
      let delta := offset stage + 0x2000 + 8 * (seed % 37)
      let a : Args := ⟨stage,0,0x400000,delta+stride stage*n,delta,n,drop⟩
      let data := fun i : Nat => BitVec.ofNat 8 ((seed >>> (8*(i%8))) ^^^ (i*37 + i/17))
      let m : Memory := fun p =>
        let i := p.toNat
        if i ≥ a.request then BitVec.ofNat 8 (drop >>> (8*(i-a.request)))
        else if i ≥ delta then data (i-delta)
        else if i ≥ lengthAt a then BitVec.ofNat 8 (n >>> (8*(i-lengthAt a)))
        else if i ≥ header a then BitVec.ofNat 8 (delta >>> (8*(i-header a)))
        else 0
      let left := UpdatePendingPartialWithdrawals.ref m a
      if left != (if drop < n then n-drop else 0) || u64At m (header a) != delta then
        throw (IO.userError "queue layout or count mismatch")
      for i in [:bytes a left] do
        if m (addr (src a+i)) != data (stride stage * drop + i) then
          throw (IO.userError "entry mismatch")
  IO.println s!"checked {rows.length} update-pending-partial-withdrawals vectors for both presets"
  return 0
