import LanternReference.GetValidatorFromDeposit

open Lantern.Models Lantern.Reference
open EthLib.Consensus (getValidatorFromDeposit)

def checkCase (amount tag seed standard modern : Nat) : Bool := Id.run do
  let key : EthLib.Cryptography.Bls.BLSPubkey := ⟨Vector.ofFn fun i => UInt8.ofNat (seed + 31*i.val)⟩
  let cred : Vector UInt8 32 := Vector.ofFn fun i =>
    UInt8.ofNat (if i.val = 0 then tag else seed + 17*i.val)
  for preset in [Preset.mainnet,.minimal] do
    for fork in [Fork.phase0,.altair,.bellatrix,.capella,.deneb,.electra,.fulu,.gloas] do
      let v := getValidatorFromDeposit (GetMaxEffectiveBalance.toEthLibPreset preset)
        (forkToEthLib fork) key cred (UInt64.ofNat amount)
      let expected := match fork with
        | .electra | .fulu | .gloas => modern
        | _ => standard
      if v.pubkey != key || v.withdrawalCredentials != cred || v.effectiveBalance.toNat != expected ||
          v.slashed || v.activationEligibilityEpoch != 0xffffffffffffffff ||
          v.activationEpoch != 0xffffffffffffffff || v.exitEpoch != 0xffffffffffffffff ||
          v.withdrawableEpoch != 0xffffffffffffffff then return false
  return true

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let lines ← IO.FS.lines path
  unless lines.size = 352 do throw (IO.userError "wrong case count")
  for line in lines do
    let [some amount, some tag, some seed, some standard, some modern] :=
      (line.splitOn ",").map String.toNat? | throw (IO.userError line)
    unless amount < 2^64 && tag < 256 && seed < 256 &&
        checkCase amount tag seed standard modern do throw (IO.userError line)
  IO.println s!"checked {lines.size} validator deposit vectors for both presets and all eight forks"
