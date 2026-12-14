import LanternReference.NodeRequestLimit

open Lantern.Reference Lantern.Reference.NodeRequestLimit

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected NodeRequestLimit CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 16526 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [stride, status, payloads, columns] =>
      if stride < 88 || stride ≥ 2 ^ 64 || stride % 8 != 0 || status != Status.OK then
        throw (IO.userError s!"invalid stream at line {i + 1}")
      for preset in [Lantern.Models.Preset.mainnet, .minimal] do
        for (k, expected) in [(Kind.payloads, payloads), (.columns, columns)] do
          let .ok n := checkedRoom k preset (UInt64.ofNat stride)
            | throw (IO.userError s!"unexpected arithmetic failure at line {i + 1}")
          if n.toNat != expected then throw (IO.userError s!"request limit mismatch at line {i + 1}")
    | _ => throw (IO.userError s!"malformed request limit at line {i + 1}")
  IO.println s!"checked {rows.length} stream strides against both ETHLIB presets and both limits"
  return 0
