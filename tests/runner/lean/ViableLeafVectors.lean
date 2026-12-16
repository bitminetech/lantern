import LanternReference.ViableLeaf

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected viable_leaf CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 977 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size < 17 || v[0]! > 24 || v.size != 14+3*v[0]! || v.any (· ≥ 2^64) then
      throw (IO.userError s!"invalid input {k}")
    for preset in [Preset.mainnet, .minimal] do
      for fork in [Fork.gloas] do
        let stride := Ancestor.stride preset
        let extent := 2224 + v[0]! * stride
        let z := v.size - (if preset == .mainnet then 6 else 3)
        let cp := 96
        let extra := 4 + 3*v[0]!
        let rootByte (i r : Nat) := BitVec.ofNat 8 (i + 1 + r * 37)
        let load (q : Nat) :=
          if q = 0 then v[1]! else if q = cp then v[3]!
          else if q = 8 then v[extra]! else if q = 56 then v[extra+1]!
          else if q = 32 then extent else if q = 296 then 2224 else if q = 304 then v[0]!
          else if q ≥ 2256 && q < 32 + extent then
            let j := (q - 2256) / stride
            match (q - 2256) % stride with
            | 64 => v[4+3*j]!
            | 80 => v[5+3*j]!
            | 88 => if j = v[1]! then v[extra+2]! else 0
            | 128 => if j = v[1]! then v[extra+3]! else 0
            | 256 => v[6+3*j]!
            | _ => 0
          else 0
        let m : Memory := fun p =>
          let q := p.toNat
          if cp+8 ≤ q && q < cp+40 then
            let r := q-(cp+8)
            rootByte v[z+1]! r ^^^ (if r = v[2]! then 128 else 0)
          else if q ≥ 2256 && q < 32 + extent && (q-2256)%stride < 32 then
            rootByte ((q-2256)/stride) ((q-2256)%stride)
          else BitVec.ofNat 8 (load (q / 8 * 8) >>> (8 * (q%8)))
        let a : Ancestor.Args := ⟨preset,fork,32,0,cp,32768,extent,v[0]!⟩
        let flag := if v[z]! = 0 then some v[z+2]! else none
        if ViableLeaf.ref m ⟨a,8⟩ != (v[z]!,flag) then
          throw (IO.userError s!"leaf mismatch {k}, fork {fork.number}")
  IO.println s!"checked {rows.length} ETHLIB Gloas leaf vectors for both presets"
  return 0
