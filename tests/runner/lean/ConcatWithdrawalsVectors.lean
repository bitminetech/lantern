import LanternReference.ConcatWithdrawals

open Lantern.Reference Lantern.Models Lantern.Reference.ConcatWithdrawals

private def listByte (n seed i : Nat) : BitVec 8 :=
  if i < 24 then
    let value := if i < 8 then 24+48*n else if i < 16 then 24 else n
    BitVec.ofNat 8 (value >>> (8*(i%8)))
  else
    let j := i-24
    BitVec.ofNat 8 ((seed >>> (8*(j%8))) ^^^ (37*j+j/17))

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected withdrawal CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 162 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [x,y,seed,same] := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if x+y > 16 || seed ≥ 2^64 || same > 1 || (same == 1 && x != y) then
      throw (IO.userError "invalid input")
    for p in [Preset.mainnet,.minimal] do
      let n := x % (if same == 1 then limit p / 2 + 1 else limit p + 1)
      let k := if same == 1 then n else y % (limit p - n + 1)
      let a : Args := ⟨p,0,if same == 1 then 0 else 1024,2048,n,k,24+48*n,24+48*k⟩
      let m : Memory := fun b =>
        if b.toNat < 1024 then listByte n seed b.toNat
        else listByte k (2^64-1-seed) (b.toNat-1024)
      let expected := ref m a
      if expected.size != n+k then throw (IO.userError "bad list size")
      for j in [:n+k] do
        let i := if j < n then j else j-n
        let key := if j < n || same == 1 then seed else 2^64-1-seed
        let word := fun off => u64At (fun q => listByte (n+k) key q.toNat) (24+48*i+off)
        let some w := expected[j]? | throw (IO.userError "missing withdrawal")
        if w.index.toNat != word 0 || w.validatorIndex.toNat != word 8 || w.amount.toNat != word 40 then
          throw (IO.userError "withdrawal fields differ")
        for b in [:20] do
          if w.address.toArray[b]? != some (listByte (n+k) key (40+48*i+b)).toNat.toUInt8 then
            throw (IO.userError "withdrawal address differs")
  IO.println s!"checked {rows.length} concat-withdrawals vectors for both presets"
  return 0
