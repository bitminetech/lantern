import LanternReference.MergeTransitionBlock

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected is_merge_transition_block CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1472 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    if v.size != 7 || v[0]! ≥ 560 || v[1]! ≥ 528 || v[2]! > 32 || v[3]! > 32 ||
        v[4]! > 4 || v[5]! > 24 || v[5]! % 8 != 0 then
      throw (IO.userError s!"invalid input {k}")
    for preset in [Preset.mainnet, .minimal] do
      let h := MergeTransitionBlock.headerPart preset
      let b := MergeTransitionBlock.payloadPart preset
      let hoff := h + 16 + v[5]!
      let poff := b + 16 + v[5]!
      let hsize := 560 + v[2]!
      let tx := 544 + (v[3]!+7)/8*8
      let psize := tx + 16*v[4]!
      let a : MergeTransitionBlock.Args := ⟨⟨preset,4096,2048,hoff+hsize⟩,0,poff+psize⟩
      let word (q : Nat) := if q = 4096 then hoff+hsize else if q = 4096+h then hoff
        else if q = 4096+h+8 then 1 else if q = 4096+hoff then hsize
        else if q = 4096+hoff+448 then 560 else if q = 4096+hoff+456 then v[2]!
        else if q = 0 then poff+psize else if q = b then poff else if q = b+8 then 1
        else if q = poff then psize else if q = poff+448 then 544
        else if q = poff+456 then v[3]! else if q = poff+528 then tx
        else if q = poff+536 then v[4]! else 0
      let m : Memory := fun p =>
        let q := p.toNat
        if (v[0]! != 0 && q == 4096+hoff+v[0]!) || (v[1]! != 0 && q == poff+v[1]!) then 128
        else BitVec.ofNat 8 (word (q/8*8) >>> (8*(q%8)))
      if MergeTransitionBlock.ref m a != v[6]! then
        throw (IO.userError s!"Bellatrix merge-block mismatch {k}")
  IO.println s!"checked {rows.length} ETHLIB merge-block vectors for both presets"
  return 0
