import LanternReference.StoreJustifiedCheckpointState

open Lantern.Reference.StoreJustifiedCheckpointState

private def check (xs : List Nat) (p : Lantern.Models.Preset) : Bool := Id.run do
  let epoch::n::count::code::amount::rest := xs | return false
  if n > 8 || count > 8 || rest.length != 4*n + count + (if code == 0 then 2*count else 0) then
    return false
  let v := rest.toArray
  let get (k : Nat) := UInt64.ofNat (v[k]?.getD 0)
  let slots := (Lantern.Reference.GetTotalActiveBalance.toEthLibPreset p).SLOTS_PER_EPOCH.toNat
  let a : Args := {
    preset := p, fork := .gloas, store := 0, state := 0, storeBytes := 0, stateBytes := 0
    registry := 0, offset := 0, size := n, count, slot := UInt64.ofNat ((epoch+1)*slots-1)
    validator := fun i => {
      pubkey := ⟨Vector.replicate 48 0⟩
      withdrawalCredentials := Vector.replicate 32 0
      effectiveBalance := get (4*i)
      activationEligibilityEpoch := 0
      activationEpoch := get (4*i+1)
      exitEpoch := get (4*i+2)
      withdrawableEpoch := 0
      slashed := get (4*i+3) != 0 }
    flags := fun i => get (4*n+i)
    checkpoint := fun _ => 0 }
  if status a != code then return false
  if code != 0 then return amount == 0
  return amount == total a && (List.range count).all fun i =>
    v[4*n+count+2*i]? == some (newBalance a i) && v[4*n+count+2*i+1]? == some (newFlags a i)

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for (row,k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    if !check fields .mainnet || !check fields .minimal then throw (IO.userError s!"result {k}")
  IO.println s!"checked {rows.length} justified checkpoint updates per preset"
  return 0
