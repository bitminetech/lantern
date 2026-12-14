import LanternReference.NodeFork

open Lantern.Reference Lantern.Reference.NodeFork

def loadWord (m : Memory) (address value : Nat) : Memory := fun p =>
  if address ≤ p.toNat && p.toNat < address + 8 then
    BitVec.ofNat 8 (value / 256 ^ (p.toNat - address))
  else m p

def word (text : String) : IO Nat := do
  let some value := text.toNat? | throw (IO.userError s!"Invalid word {text}")
  unless value < 2 ^ 64 do throw (IO.userError s!"Word outside u64 {text}")
  return value

def check (row : String) : IO (Lantern.Models.Preset × Nat) := do
  let [presetText, slotText, altair, bellatrix, capella, deneb, electra, fulu, gloas, forkText] :=
    row.splitOn " " | throw (IO.userError s!"Invalid row {row}")
  let preset ← match presetText with
    | "mainnet" => pure Lantern.Models.Preset.mainnet
    | "minimal" => pure Lantern.Models.Preset.minimal
    | _ => throw (IO.userError s!"Invalid preset {presetText}")
  let slot ← word slotText
  let epochs ← [altair, bellatrix, capella, deneb, electra, fulu, gloas].mapM word
  let expected ← word forkText
  let a : Args := ⟨preset, 0x1000, 0x2000, 0x3000⟩
  let m := (epochs.zipIdx 1).foldl (fun m (value, number) =>
    loadWord m (a.schedule + 16 * number) value) (loadWord (fun _ => 0xa5#8) a.slot slot)
  let got := ref m a
  unless got == some expected do
    throw (IO.userError s!"Fork mismatch for {row}, got {repr got}")
  return (preset, expected)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one vector file")
  let rows := ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty)
  let results ← rows.mapM check
  unless rows.length == 582 do
    throw (IO.userError s!"Incorrect corpus size {rows.length}")
  for preset in [Lantern.Models.Preset.mainnet, .minimal] do
    for fork in List.range 8 do
      unless results.contains (preset, fork) do
        throw (IO.userError s!"Missing result for {repr preset} fork {fork}")
  IO.println s!"Node fork: {rows.length} results match pinned ETHLIB"
