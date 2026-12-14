import LanternReference.AppendAddressWithdrawal

open Lantern.Models Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected withdrawal CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1120 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [pattern, count, number, validator, amount, status] =>
      let top := 2^64-1
      if pattern != i || count != (i/7)%4 ||
          number != #[0,1,top-1,top,2^(i%64),top-i,2^63][i%7]! ||
          validator != top-i*1099511628211 || amount != (i*0x9E3779B97F4A7C15)%(2^64) then
        throw (IO.userError s!"bad withdrawal inputs at {i}")
      let row := fun j : Nat =>
        if i < 1024 then (if i / 8 == j then 2^(i%8) else 0)
        else ((i-1024)*17 + j*53) % 256
      let m : Memory := fun p =>
        let q := p.toNat
        if q ≥ 4096 then BitVec.ofNat 8 (row (q-4096))
        else
          let w := if q/8 == 2 then count else if q/8 == 128 then number
            else if q/8 == 129 then validator else if q/8 == 130 then amount else 0
          BitVec.ofNat 8 (w >>> (8*(q%8)))
      for preset in [Preset.mainnet, Preset.minimal] do
        let a : WithdrawalAppend.Args := ⟨preset,0,1024,1032,4096,1040,24+(count+1)*48,count,number⟩
        if count ≥ WithdrawalAppend.maxCount preset then throw (IO.userError "invalid count")
        match WithdrawalAppend.ref .address m a with
        | .error _ =>
          if status != 4 || number != top then throw (IO.userError s!"unexpected failure at {i}")
        | .ok (ws, next) =>
          if status != 0 || next.toNat != number+1 || ws.size != count+1 then
            throw (IO.userError s!"wrong status, count or next index at {i}")
          let some w := ws[count]? | throw (IO.userError "missing withdrawal")
          if w.index.toNat != number || w.validatorIndex.toNat != validator || w.amount.toNat != amount then
            throw (IO.userError s!"wrong withdrawal values at {i}")
          for j in [:20] do
            if w.address[j]!.toNat != row (0+j) then throw (IO.userError s!"wrong address at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB withdrawal appends on both presets"
  return 0
