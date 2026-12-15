import LanternReference.ActivationChurn

open Lantern.Reference Lantern.Models Lantern.Reference.ActivationChurn
open Lantern.Reference.GetTotalActiveBalance (validatorsOffset toEthLibPreset beaconStateFixedBytes)

private def put64 (m : Memory) (a v : Nat) : Memory :=
  fun p => if a ≤ p.toNat ∧ p.toNat < a+8 then
    BitVec.ofNat 8 (v >>> (8*(p.toNat-a))) else m p

def main (args : List String) : IO UInt32 := do
  let [name,path] := args | throw (IO.userError "expected churn kind and CSV")
  let k : Kind := if name = "exit" then .exit else .balance
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 768 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [count,x,y,epoch,lo,q,r,cap,status,result,shared,activation] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad vector")
    for preset in [Preset.minimal,.mainnet] do
      let off := validatorsOffset preset
      let data := beaconStateFixedBytes preset .gloas
      let stateBytes := data+136*count
      let fields : List (Nat × Nat) := [
        (0,stateBytes),(48,epoch*(toEthLibPreset preset).SLOTS_PER_EPOCH.toNat),
        (off,data),(off+8,count),(off+16,data+128*count),(off+24,count),
        (data+80,x),(data+112,2^64-1),(data+208,y),(data+232,2),(data+240,3),
        (0x500000+160,q),(0x500000+1368,r),(0x500000+176,lo),(0x500000+184,shared),(0x500000+1384,activation),(0x600000,cap)]
      let m := fields.foldl (fun m (p,v) => put64 m p v) (fun _ => 0)
      let a : Args := ⟨⟨preset,0,0x600000,0x700000,.gloas,stateBytes,cap⟩,0x500000⟩
      let (st,v) ← if cap < GetTotalActiveBalance.requiredScratchSize m a.toBalance then pure (1,0)
        else match ref k m a with
        | .ok n => pure (0,n.toNat)
        | .error (.balanceOverflow _) => pure (4,0)
        | .error _ => throw (IO.userError "unexpected ETHLIB error")
      if status != st || result != v then throw (IO.userError s!"wrong churn in {row}")
  IO.println s!"checked {rows.length} {name} churn vectors for both presets"
  return 0
