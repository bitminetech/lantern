import LanternReference.ChurnUpdate

open Lantern.Reference Lantern.Models Lantern.Reference.ChurnUpdate
open Lantern.Reference.GetTotalActiveBalance (validatorsOffset toEthLibPreset beaconStateFixedBytes)

private def put64 (m : Memory) (a v : Nat) : Memory :=
  fun p => if a ≤ p.toNat ∧ p.toNat < a+8 then
    BitVec.ofNat 8 (v >>> (8*(p.toNat-a))) else m p

def main (args : List String) : IO UInt32 := do
  let [name,path] := args | throw (IO.userError "expected CSV")
  let k : Kind := if name = "exit" then .exit else .consolidation
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [count,x,y,epoch,lo,q,r,cap,shared,earliest,left,amount,s1,v1,e1,l1,s2,v2,e2,l2] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad vector")
    for preset in [Preset.minimal,.mainnet] do
      for fork in [Fork.electra,.fulu,.gloas] do
        let off := validatorsOffset preset
        let data := beaconStateFixedBytes preset fork
        let stateBytes := data+136*count
        let b := queueOffset k preset fork
        let fields : List (Nat × Nat) := [
          (0,stateBytes),(48,epoch*(toEthLibPreset preset).SLOTS_PER_EPOCH.toNat),
          (off,data),(off+8,count),(off+16,data+128*count),(off+24,count),
          (data+80,x),(data+112,2^64-1),(data+208,y),(data+232,2),(data+240,3),
          (b,left),(b+8,earliest),(0x800000,amount),(0x500000+1368,r),
          (0x500000+160,q),(0x500000+1376,r),(0x500000+176,lo),(0x500000+184,shared),(0x600000,cap)]
        let m := fields.foldl (fun m (p,v) => put64 m p v) (fun _ => 0)
        let a : Args := ⟨⟨⟨preset,0,0x600000,0x700000,fork,stateBytes,cap⟩,0x500000⟩,0x800000,0x900000⟩
        let expected := if fork == .gloas then (s2,v2,e2,l2) else (s1,v1,e1,l1)
        let actual := if cap < GetTotalActiveBalance.requiredScratchSize m a.toBalance then
            (1,0,earliest,left)
          else match reference k m a with
          | .ok (e,c) => (0,0,e.toNat,c.toNat)
          | .error _ => (0,4,earliest,left)
        if actual != expected then throw (IO.userError s!"wrong queue result in {row}")
  IO.println s!"checked {6 * rows.length} ETHLIB {name} queue cases"
  return 0
