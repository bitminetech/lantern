import LanternReference.BuilderPaymentQuorum

open Lantern.Reference Lantern.Models Lantern.Reference.BuilderPaymentQuorum
open Lantern.Reference.GetTotalActiveBalance (validatorsOffset toEthLibPreset beaconStateFixedBytes)

private def put64 (m : Memory) (a v : Nat) : Memory :=
  fun p => if a ≤ p.toNat ∧ p.toNat < a+8 then
    BitVec.ofNat 8 (v >>> (8*(p.toNat-a))) else m p

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected quorum CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 160 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [count,x,y,epoch,cap,status,mainnet,minimal] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad vector")
    for preset in [Preset.minimal,.mainnet] do
      let off := validatorsOffset preset
      let data := beaconStateFixedBytes preset .gloas
      let stateBytes := data+136*count
      let fields : List (Nat × Nat) := [
        (0,stateBytes),(48,epoch*(toEthLibPreset preset).SLOTS_PER_EPOCH.toNat),
        (off,data),(off+8,count),(off+16,data+128*count),(off+24,count),
        (data+80,x),(data+112,2^64-1),(data+208,y),(data+232,2),(data+240,3),
        (0x600000,cap)]
      let m := fields.foldl (fun m (p,v) => put64 m p v) (fun _ => 0)
      let a : Args := ⟨preset,0,0x600000,0x700000,.gloas,stateBytes,cap⟩
      let (st,v) ← if cap < GetTotalActiveBalance.requiredScratchSize m a then pure (1,0)
        else match ref m a with
        | .ok n => pure (0,n.toNat)
        | .error (.balanceOverflow _) => pure (4,0)
        | .error _ => throw (IO.userError "unexpected ETHLIB error")
      let result := if preset == .minimal then minimal else mainnet
      if status != st || result != v then throw (IO.userError s!"wrong quorum in {row}")
  IO.println s!"checked {rows.length} builder quorum vectors for both presets"
  return 0
