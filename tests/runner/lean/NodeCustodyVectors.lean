import LanternReference.NodeCustody

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected custody CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1280 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size < 8 || v[4]! > 5 || v[5]! > 8 || v.size != 8 + v[4]! + 2*v[5]! ||
        v.any (· ≥ 2^64) then throw (IO.userError s!"invalid input {k}")
    for preset in [Preset.mainnet, .minimal] do
      let vo := NodeCustody.validatorsOffset preset
      let a : NodeCustody.Args :=
        ⟨preset,0,600000,620000,630000,vo+16+128*v[4]!,4256+136*v[5]!,vo+16,v[4]!,4256,v[5]!⟩
      let load (q : Nat) :=
        if q = a.epoch then v[0]! else if q = a.node+1112 then v[1]!
        else if q = a.node+1104 then v[2]! else if q = a.node+1024 then v[3]!
        else if q = vo then a.validators else if q = vo+8 then a.size
        else if q = a.node+4240 then a.proposers else if q = a.node+4248 then a.count
        else if q ≥ a.node+a.proposers then
          let off := q - (a.node+a.proposers)
          if off%136 < 16 then v[6+a.size+2*(off/136)+(off%136)/8]! else 0
        else if q ≥ a.validators && q < a.stateBytes && (q-a.validators)%128 == 80 then
          v[6+(q-a.validators)/128]!
        else 0
      let m : Memory := fun p => BitVec.ofNat 8 (load (p.toNat / 8 * 8) >>> (8 * (p.toNat%8)))
      let result := NodeCustody.decode (NodeCustody.ref m a)
      if result.status != v[v.size-2]! || (result.status == 0 && result != .ok v.back!) then
        throw (IO.userError s!"custody mismatch {k}")
  IO.println s!"checked {rows.length} custody vectors for both presets"
  return 0
