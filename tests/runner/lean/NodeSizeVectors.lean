import LanternReference.NodeSize

open Lantern.Reference.NodeSize

def compareSize : Except EthLib.Base.ArithError UInt64 → Nat → Nat → Bool
  | .ok amount, status, size => status == 0 && amount.toNat == size
  | .error .overflow, status, size => status == 4 && size == 0
  | .error _, _, _ => false

def checkRow (line : String) : Bool :=
  match (line.splitOn ",").mapM String.toNat? with
  | some columns =>
    let r : Room := fun f => UInt64.ofNat (columns[f.offset / 8]!)
    columns.length == 23 &&
      compareSize (checkedSize r) columns[19]! columns[20]! &&
      compareSize (Lantern.Reference.DbSize.checkedSize (r .dbSlots) (r .dbRoots))
        columns[21]! columns[22]!
  | none => false

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected the generated sizing CSV")
  let rows := (← IO.FS.lines path)
  if rows.isEmpty then throw (IO.userError "empty sizing CSV")
  for i in [:rows.size] do
    unless checkRow rows[i]! do
      throw (IO.userError s!"sizing reference mismatch at row {i + 1}: {rows[i]!}")
  IO.println s!"{rows.size} Node and database sizing vectors agree with the pinned EthLib adapter"
  return 0
