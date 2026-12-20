import LanternReference.GetCommitteeCountPerSlot

open Lantern.Reference Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot
open EthLib.Consensus (committeeCountOf)

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected committee count vectors")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 192 then throw (IO.userError "wrong vector count")
  let mut seeds := #[]
  for p in [Preset.mainnet, Preset.minimal] do
    for ep in [23,2^64-1] do
      let a : Args := ⟨p,0,0x400000,0,0,0,0,0,0,0⟩
      let m : Memory := fun q =>
        if q.toNat ≥ a.epoch then BitVec.ofNat 8 (ep >>> ((q.toNat-a.epoch)*8)) else 0
      seeds := seeds.push ((seed m a).toOption.map fun v => v.toList.map UInt8.toNat)
  for (row, i) in rows.zipIdx do
    let some (kind :: n :: activeN :: epoch :: mode :: room :: status :: resultN :: hash) :=
      (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"bad row {i}")
    let p : Preset := if kind == 0 then .mainnet else .minimal
    let limit := 2^divisorShift p
    let top := maximum p * limit
    let vals := #[0,1,limit-1,limit,limit+1,2*limit-1,2*limit,2*limit+1,3*limit,top-1,top,top+1]
    let k := vals[i/8%12]!
    let needed := 1048600 + 8*n
    let sizes := #[8,needed-1,needed,needed,needed+32,needed,needed,needed]
    if kind != i/96 || mode != i%8 || n != (if k == 0 then 0 else k+3) ||
        activeN != (if mode == 7 then 0 else k) || epoch != (if mode == 7 then 2^64-1 else 23) ||
        room != sizes[mode]! || hash.length != 32 then
      throw (IO.userError s!"wrong fixture {i}")
    let expected := (committeeCountOf (GetActiveValidatorIndices.toEthLibPreset p) activeN.toUInt64).toNat
    if status != (if room < needed then Status.BUFFER_TOO_SMALL else Status.OK) ||
        resultN != (if room < needed then 0 else expected) then
      throw (IO.userError s!"wrong result {i}")
    let expectedSeed := seeds[2*kind + (if mode == 7 then 1 else 0)]!
    if expectedSeed != (if mode == 7 then none else some hash) then
      throw (IO.userError s!"wrong attester seed {i}")
  IO.println s!"checked {rows.length} ETHLIB committee counts"
  return 0
