import LanternReference.PubkeyCacheInit

open Lantern.Models Lantern.Reference Lantern.Reference.PubkeyCacheInit

def expected (p : Preset) (n extent : Nat) : List Nat :=
  let status := statusFor p n extent
  let writes := if status = 0 then fixedWrites p n ++ entryWrites p n else []
  [n, extent, status, writes.length] ++ writes.flatMap (fun (offset, value) => [offset, value])

def parse (line : String) : Option (List Nat) :=
  (line.splitOn ",").mapM String.toNat?

def main (args : List String) : IO UInt32 := do
  let [name, path] := args | throw (IO.userError "expected preset and vector path")
  let preset ← match name with
    | "mainnet" => pure Preset.mainnet
    | "minimal" => pure Preset.minimal
    | _ => throw (IO.userError "unexpected preset")
  let vectors ← IO.FS.lines path
  if vectors.isEmpty then throw (IO.userError "empty vectors")
  for line in vectors do
    let some row := parse line | throw (IO.userError "malformed vector")
    let n :: extent :: _ := row | throw (IO.userError "missing inputs")
    if row != expected preset n extent then
      throw (IO.userError s!"mismatch at {n}, extent {extent}")
  IO.println s!"{vectors.size} {name} initializer vectors matched the pinned reference"
  pure 0
