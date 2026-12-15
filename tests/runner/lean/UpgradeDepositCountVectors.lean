import LanternReference.UpgradeDepositCount

open Lantern.Reference Lantern.Models EthLib.Base

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected queue CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2042 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [count, k, tag, fill, epoch, amount, status, expected] =>
      let top := 2^64 - 1
      let amounts : Array Nat := #[0,31999999999,32000000000,32000000001,top]
      if status != Status.OK || count > 16 || k > count ||
         (i < 512 && (count != 1 || k != 0 || tag != i/2 || fill != 255-tag ||
                     epoch != top-i%2 || amount != top)) ||
         (i ≥ 512 && (count*(count+1)/2+k != (i-512)/10 || tag != 1+(i-512)%10/5 ||
                      amount != amounts[(i-512)%5]! || fill != 165 || epoch != 0)) then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let x := p.toNat
        let j := x / 128
        let byte (v : Nat) := BitVec.ofNat 8 (v >>> (8*(x%8)))
        if x ≥ 4096 then byte (if x ≥ 4104 then count else 128)
        else if x ≥ 2048 then byte amount
        else if x%128 = 48 then BitVec.ofNat 8 tag
        else if x%128/8 = 13 then byte (if (j+count/2)%count < k then top else epoch)
        else BitVec.ofNat 8 fill
      for preset in [Preset.mainnet, Preset.minimal] do
        if UpgradeDepositCount.ref m ⟨preset, 0, 4096, 2048, 4112, count⟩ != expected then
          throw (IO.userError s!"ETHLIB deposit count mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB deposit count vectors for both presets"
  return 0
