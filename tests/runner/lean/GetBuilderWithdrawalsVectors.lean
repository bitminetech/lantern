import EthLib.Consensus.Transition.Upgrade
import LanternReference.GetBuilderWithdrawals
import EthLib.Consensus.Transition.Genesis

open EthLib.Consensus EthLib.Base EthLib.Serialization.Ssz

private def base (p : Lantern.Models.Preset) :=
  Lantern.Reference.GetIndexForNewBuilder.stateAt p (fun _ => 0) 0

private def verify (model : Lantern.Models.Preset) (rows : List String) : IO Unit := do
  let p := Lantern.Reference.GetIndexForNewBuilder.toEthLibPreset model
  let initial := base model
  for (row,i) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if fields.length != 12 || fields.any (· >= 2^64) then throw (IO.userError "invalid u64 vector")
    let t := fields.toArray
    let items : Array BuilderPendingWithdrawal := (Array.range t[0]!).map fun j =>
      let bytes := ((fields.drop 3 |>.take 3).flatMap fun v =>
        (ByteOrder.toLE 8 ((v+j)%2^64)).toList).toArray
      ⟨Vector.ofFn fun k => bytes[k.val]!, (t[6]!+j).toUInt64, (t[7]!+j).toUInt64⟩
    let state := { initial with builderPendingWithdrawals := fun _ => ⟨items⟩ }
    let prior : Array Withdrawal := Array.replicate t[1]! ⟨0,0,Vector.replicate 20 0,0⟩
    let atStatus := if p.MAX_WITHDRAWALS_PER_PAYLOAD == 16 then 8 else 10
    let error := IO.userError s!"ETHLIB mismatch at row {i}"
    match getBuilderWithdrawals state (by decide) t[2]!.toUInt64 prior with
    | .error (.priorWithdrawalsAtLimit _ _) => if t[atStatus]! != 13 then throw error
    | .error (.accessor (.arith .overflow)) => if t[atStatus]! != 4 then throw error
    | .error _ => throw error
    | .ok (ws,next,n) =>
      if t[atStatus]! != 0 || ws.size != n || n != t[atStatus+1]! || next.toNat != t[2]!+n then throw error
      for j in [:n] do
        let some w := ws[j]? | throw error
        let some item := items[j]? | throw error
        if w.index.toNat != t[2]!+j || w.validatorIndex.toNat != (item.builderIndex.toNat ||| 2^40) ||
           w.address != item.feeRecipient || w.amount != item.amount then throw error

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  verify .mainnet rows
  verify .minimal rows
  IO.println "checked 256 ETHLIB builder withdrawal cases"
  return 0
