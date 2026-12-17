import LanternReference.AppMetRoom

open Lantern.Reference Lantern.Reference.AppMetRoom

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected action reservation CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 6144 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [cap, used, request, fill, status, offset] =>
      let fields := #[cap,used,request]
      let m : Memory := fun p => BitVec.ofNat 8
        (fields[p.toNat / 8]?.getD 0 >>> (8*(p.toNat%8)))
      let a : Args := ⟨0,4096⟩
      if fill > 255 || status != code m a || (status == 0 && offset != ref m a 0) then
        throw (IO.userError s!"wrong action reservation at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB action reservation cases"
  return 0
