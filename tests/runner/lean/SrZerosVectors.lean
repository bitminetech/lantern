import LanternReference.SrZeros

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let lines ← IO.FS.lines path
  unless lines.size = 1312 do throw (IO.userError "wrong table length")
  for i in [:lines.size] do
    let line := lines[i]!
    let [some j, some b] := (line.splitOn ",").map String.toNat?
      | throw (IO.userError "bad row")
    unless i == j && b == (Lantern.Reference.SrZeros.rootByte i).toNat do
      throw (IO.userError s!"wrong byte {i}")
  IO.println "checked 41 ETHLIB zero roots (1312 bytes)"
