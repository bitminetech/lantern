import LanternReference.GenesisSize

open Lantern.Models
open Lantern.Reference.GenesisSize

private def checkFile (preset : Preset) (file : String) : IO Nat := do
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (· != "")
  if lines.isEmpty then throw (IO.userError "Missing Phase 0 sizing vectors")
  for line in lines do
    match (line.splitOn ",").map String.toNat? with
    | [some deposits, some v, some votes, some summaries, some dp, some pw,
       some co, some roots, some att, some builders, some bw, some status, some size] =>
      let room : StateRoom :=
        ⟨UInt64.ofNat v, UInt64.ofNat votes, UInt64.ofNat summaries, UInt64.ofNat dp,
          UInt64.ofNat pw, UInt64.ofNat co, UInt64.ofNat roots, UInt64.ofNat att,
          UInt64.ofNat builders, UInt64.ofNat bw⟩
      let result := match checkedSize preset (UInt64.ofNat deposits) room with
        | .ok n => (0, n.toNat)
        | .error .overflow => (4, 0)
        | .error _ => (2, 0)
      unless result == (status, size) do
        throw (IO.userError s!"Phase 0 sizing reference disagrees with {line}: {result}")
    | _ => throw (IO.userError s!"Malformed Phase 0 sizing vector: {line}")
  pure lines.length

def main : List String → IO UInt32
  | [mainnet, minimal] => do
    let mainnetCount ← checkFile .mainnet mainnet
    let minimalCount ← checkFile .minimal minimal
    IO.println s!"PASS {mainnetCount} mainnet and {minimalCount} minimal vectors against the pinned EthLib adapter"
    pure 0
  | _ => do
    IO.eprintln "usage: lake env lean --run tests/runner/lean/GenesisSizeVectors.lean MAINNET_CSV MINIMAL_CSV"
    pure 2
