import Lean.Data.Json
import LanternReference.IsMergeTransitionComplete

/-! Run the pinned EthLib predicate over each generated Bellatrix memory fixture. -/
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete

private structure Case where
  name : String
  headerShift : Nat
  extraShift : Nat
  extraCount : Nat
  nestedRoom : Nat
  stateRoom : Nat
  accessibleRoom : Nat
  changeAt : Nat
  changeByte : Nat
  flag : Nat
  deriving Lean.FromJson

private def verify (preset : Lantern.Models.Preset) (v : Case) : IO Unit := do
  let part := headerPart preset
  let h := stateFixed preset + v.headerShift
  let x := headerFixed + v.extraShift
  let nested := x + roundUp8 v.extraCount + v.nestedRoom
  let total := h + nested + v.stateRoom
  let a : Args := ⟨preset, 0, total + v.accessibleRoom + 64, total + v.accessibleRoom⟩
  let words := [(0, total), (part, h), (part + 8, 1), (h, nested), (h + 448, x),
    (h + 456, v.extraCount)]
  let m : Memory := fun p =>
    if v.changeByte > 0 && p.toNat == h + v.changeAt then BitVec.ofNat 8 v.changeByte
    else match words.find? (fun (b, _) => b ≤ p.toNat && p.toNat < b + 8) with
      | none => 0
      | some (b, word) => BitVec.ofNat 8 (word >>> (8 * (p.toNat - b)))
  let actual := flag m a
  unless actual == v.flag do
    throw (IO.userError s!"{v.name}: pinned result {actual}, fixture result {v.flag}")

def main (args : List String) : IO UInt32 := do
  let [input] := args | throw (IO.userError "pass a fixture JSON input")
  let raw ← IO.FS.readFile input
  let cases : List Case ← match Lean.Json.parse raw >>= Lean.fromJson? with
    | .ok cases => pure cases
    | .error err => throw (IO.userError err)
  for p in [.mainnet, .minimal] do
    for v in cases do verify p v
  IO.println s!"Both presets agreed with pinned EthLib on all {cases.length} vectors"
  return 0
