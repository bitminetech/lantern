import LanternReference.ApiPendingKind

open Lantern.Reference Lantern.Reference.ApiPendingKind

def check (line : String) : IO Bool := do
  match line.splitOn " " with
  | [opText, kindText] =>
    let some op := opText.toNat? | throw (IO.userError s!"Invalid operation row {line}")
    let some expected := kindText.toInt? | throw (IO.userError s!"Invalid kind row {line}")
    unless op < 2 ^ 64 && expected >= -1 && expected <= 4 do
      throw (IO.userError s!"Invalid vector row {line}")
    let got := ((select op).map (Int.ofNat ∘ NodePending.Kind.number)).getD (-1)
    unless got == expected && dispatch (addr op) == (expected >= 0) do
      throw (IO.userError s!"Operation {op} returned kind {got} and guard {dispatch (addr op)}")
    return expected >= 0
  | _ => throw (IO.userError s!"Invalid operation row {line}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one vector file")
  let rows := ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty)
  let results ← rows.mapM check
  let accepted := results.count true
  unless rows.length == 261 && accepted == 5 do
    throw (IO.userError s!"Incorrect corpus size {rows.length} with {accepted} pending operations")
  IO.println s!"API pending kind: {accepted} call results and {rows.length} operation guards match Lean"
