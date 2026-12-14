import LanternReference.NodeForkLimit

open Lantern.Reference Lantern.Reference.NodeForkLimit

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected NodeForkLimit CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3912 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [stride, f, d, e, status, blocks, blobs] =>
      if stride < 88 || stride ≥ 2 ^ 64 || stride % 8 != 0 || f >= 8 || d >= 2^64 || e >= 2^64 || status != Status.OK then
        throw (IO.userError s!"invalid stream at line {i + 1}")
      for preset in [Lantern.Models.Preset.mainnet, .minimal] do
        for (k, expected) in [(Kind.blocks, blocks), (.blobs, blobs)] do
          let n := reference k preset stride.toUInt64 (fork f) d.toUInt64 e.toUInt64
          if n != expected then throw (IO.userError s!"request limit mismatch at line {i + 1}")
    | _ => throw (IO.userError s!"malformed request limit at line {i + 1}")
  IO.println s!"checked {rows.length} fork and stream vectors against both ETHLIB presets and both limits"
  return 0
