import EthLib.Consensus.Transition.Upgrade
import LanternReference.GetBuildersSweepWithdrawals
import EthLib.Consensus.Transition.Genesis

open EthLib.Consensus EthLib.Base EthLib.Serialization.Ssz

private def base (p : Lantern.Models.Preset) :=
  Lantern.Reference.GetIndexForNewBuilder.stateAt p (fun _ => 0) 0

private def verify (model : Lantern.Models.Preset) (rows : List String) : IO Unit := do
  let p := Lantern.Reference.GetIndexForNewBuilder.toEthLibPreset model
  let initial := base model
  for (row,i) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError "bad vector")
    if fields.length != 77 || fields.any (· >= 2^64) then throw (IO.userError "invalid u64 vector")
    let t := fields.toArray
    let address := fun (j : Nat) => Vector.ofFn fun k : Fin 20 => (t[7]!+17*j+k.val).toUInt8
    let items : Array Builder := (Array.range t[0]!).map fun j =>
      ⟨⟨Vector.replicate 48 0⟩,0,address j,(t[5]!+3*j).toUInt64,0,(t[6]!+j%4).toUInt64⟩
    let state := { initial with
      slot := t[4]!.toUInt64
      builders := fun _ => ⟨items⟩
      nextWithdrawalBuilderIndex := fun _ => t[1]!.toUInt64 }
    let prior : Array Withdrawal := (Array.range t[2]!).map fun j =>
      let index := if t[9]! == 1 then t[1]! else t[1]!+j
      ⟨0,convertBuilderIndexToValidatorIndex index.toUInt64,Vector.replicate 20 0,t[8]!.toUInt64⟩
    let pos := if p.MAX_WITHDRAWALS_PER_PAYLOAD == 16 then 11 else 44
    let error := IO.userError s!"ETHLIB mismatch at row {i}"
    match getBuildersSweepWithdrawals state (by decide) t[3]!.toUInt64 prior with
    | .error (.priorWithdrawalsAtLimit _ _) => if t[pos]! != 13 then throw error
    | .error (.accessor (.arith .overflow)) => if t[pos]! != 4 then throw error
    | .error (.accessor (.builderIndexOutOfRange _)) => if t[pos]! != 31 then throw error
    | .error _ => throw error
    | .ok (ws,next,n) =>
      if t[pos]! != 0 || n != t[pos+1]! || ws.size != t[pos+2]! || next.toNat != t[3]!+ws.size then throw error
      for j in [:ws.size] do
        let some w := ws[j]? | throw error
        let builder := t[pos+3+2*j]!
        if w.index.toNat != t[3]!+j || w.validatorIndex.toNat != (builder ||| 2^40) ||
           w.address != address builder || w.amount.toNat != t[pos+4+2*j]! then throw error

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  verify .mainnet rows
  verify .minimal rows
  IO.println "checked 256 ETHLIB builder sweep withdrawal cases"
  return 0
