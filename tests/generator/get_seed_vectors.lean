import LanternReference.GetSeed

/-! Emit seed ABI vectors from the pinned consensus accessor. -/

open Lantern.Reference Lantern.Reference.GetSeed
open Lantern.Reference.GetRandaoMix (beaconStateMinBytes epochsPerHistoricalVector randaoMixesOffset)
open Lantern.Models (Preset)

private def requestedEpochs (p : Preset) : List Nat :=
  let count := epochsPerHistoricalVector p
  let maxEpoch := 2^64 - 1
  let firstOverflow := 2^64 - count
  [0, 1, 2, count - 1, count, count + 1, 2^32 + 0x010203,
    2^63, firstOverflow - 2, firstOverflow - 1, firstOverflow,
    firstOverflow + 1, firstOverflow + 2, firstOverflow + 3, maxEpoch]

private def domainByte (caseIndex offset : Nat) : Nat := (0x48 + 19 * caseIndex + 23 * offset) % 256

private def fixtureMemory (a : Args) (epoch caseIndex : Nat) : Memory :=
  fun addr =>
    let p := addr.toNat
    let mixStart := a.state + randaoMixesOffset a.preset
    if a.epoch ≤ p ∧ p < a.epoch + 8 then
      BitVec.ofNat 8 (epoch / 256 ^ (p - a.epoch))
    else if a.domain_type ≤ p ∧ p < a.domain_type + 4 then
      BitVec.ofNat 8 (domainByte caseIndex (p - a.domain_type))
    else if mixStart ≤ p ∧ p < mixStart + 32 * epochsPerHistoricalVector a.preset then
      let offset := p - mixStart
      let index := offset / 32
      BitVec.ofNat 8 (97 * index + index / 256 + 29 * (offset % 32) + 19)
    else
      0

private def cBytes (bytes : List Nat) : String :=
  "{" ++ String.intercalate ", " (bytes.map toString) ++ "}"

private def render (a : Args) (epoch caseIndex : Nat) : IO String := do
  let memory := fixtureMemory a epoch caseIndex
  let expected := ethLibSeed memory a
  let expectedOverflow := 2^64 ≤ epoch + epochsPerHistoricalVector a.preset
  let (status, digest) ← match expected with
    | .ok digest =>
      if expectedOverflow then
        throw <| IO.userError s!"EthLib did not report overflow at epoch {epoch}"
      else pure (0, digest.toArray.toList.map UInt8.toNat)
    | .error (.arith .overflow) =>
      if expectedOverflow then pure (4, List.replicate 32 0xA5)
      else throw <| IO.userError s!"EthLib reported early overflow at epoch {epoch}"
    | .error _ => throw <| IO.userError s!"unexpected EthLib error at epoch {epoch}"
  let domain := (List.range 4).map (domainByte caseIndex)
  return "  {UINT64_C(" ++ toString epoch ++ "), " ++ cBytes domain ++ ", " ++
    toString status ++ ", " ++ cBytes digest ++ "},"

def main (args : List String) : IO UInt32 := do
  let [name, path] := args | throw <| IO.userError "pass a preset and the output C header path"
  let p ← match name with
    | "mainnet" => pure Preset.mainnet
    | "minimal" => pure Preset.minimal
    | _ => throw <| IO.userError s!"unknown preset {name}"
  let a : Args := ⟨p, 0x100000, 0x600000, 0x600008, 0x600010, beaconStateMinBytes p⟩
  let rows ← (requestedEpochs p).zipIdx.mapM (fun (epoch, index) => render a epoch index)
  IO.FS.writeFile path <|
    "/* Generated from the pinned EthLib.Consensus.getSeed accessor. */\n" ++
    "#define STATE_BYTES " ++ toString (beaconStateMinBytes p) ++ "\n" ++
    "#define RANDAO_OFFSET " ++ toString (randaoMixesOffset p) ++ "\n" ++
    "#define RANDAO_COUNT " ++ toString (epochsPerHistoricalVector p) ++ "\n" ++
    "static const struct seed_vector vectors[] = {\n" ++ String.intercalate "\n" rows ++ "\n};\n"
  return 0
