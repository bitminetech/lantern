import LanternReference.MerkleZeros

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let lines ← IO.FS.lines path
  unless lines.size = 1280 do throw (IO.userError "wrong table length")
  for i in [:lines.size] do
    let line := lines[i]!
    let [some j, some b] := (line.splitOn ",").map String.toNat?
      | throw (IO.userError "bad row")
    unless i == j && b == (Lantern.Reference.MerkleZeros.rootByte i).toNat do
      throw (IO.userError s!"wrong byte {i}")
  IO.println "checked 40 ETHLIB zero roots (1280 bytes)"
