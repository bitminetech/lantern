import LanternReference.UpdatePayloadExpectedWithdrawals

open Lantern.Reference Lantern.Reference.UpdatePayloadExpectedWithdrawals

private def octet (n j : Nat) := BitVec.ofNat 8 (n / 256^j)

private def record (seed i : Nat) : EthLib.Consensus.Withdrawal :=
  ⟨UInt64.ofNat (2^64-1-17*i-seed),UInt64.ofNat (131*i+seed),
    Vector.ofFn (fun j => UInt8.ofNat (3*i+17*j.val+seed)),
    UInt64.ofNat (2^63+37*i+seed)⟩

private def word (n : Nat) := Array.ofFn (fun i : Fin 8 => octet n i.val)

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected withdrawals CSV path")
  let lines := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if lines.length != 880 then throw (IO.userError "wrong vector count")
  for (row,k) in lines.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let [limit,n,seed,room,status] := fields | throw (IO.userError s!"fields {k}")
    let preset := if limit == 16 then Lantern.Models.Preset.mainnet else .minimal
    if limit != (toEthLibPreset preset).MAX_WITHDRAWALS_PER_PAYLOAD.toNat || n > limit then
      throw (IO.userError s!"limit {k}")
    let offset := GetPtc.extent preset
    let a : Args := ⟨preset,0,0x800000,offset+room,24+n*48⟩
    let records := Array.ofFn (fun i : Fin n => record seed i.val)
    let bytes := records.foldl (fun acc r =>
      acc ++ word r.index.toNat ++ word r.validatorIndex.toNat ++ r.address.toArray.map UInt8.toBitVec ++
        Array.replicate 4 0xa5 ++ word r.amount.toNat) #[]
    let m : Memory := fun q =>
      let i := q.toNat
      if i ≥ a.list+24 then bytes[i-a.list-24]?.getD 0
      else if i ≥ a.list+16 then octet n (i-a.list-16)
      else if i ≥ head preset then octet offset (i-head preset)
      else octet (offset+room) i
    if count m a != n || span m a != bytes.size || decide (sufficient m a) != (status == 0) then
      throw (IO.userError s!"capacity {k}")
    let .ok t := ref m a (DecreaseBalance.stateAt preset (fun _ => 0) 0)
      | throw (IO.userError s!"transition {k}")
    if (t.payloadExpectedWithdrawals (by decide)).data != records then
      throw (IO.userError s!"withdrawals {k}")
  IO.println s!"checked {lines.length} ETHLIB expected withdrawal vectors"
  return 0
