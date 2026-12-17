import LanternReference.NodeP2pAppend

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected P2P append CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1920 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [count, mask, bytes, added, used, free] =>
      if count ≥ 16 || mask > 65535 || used > 136 || free > 2048 then
        throw (IO.userError s!"invalid case at {i}")
      let mut words : Array Nat := #[]
      let mut expected : Array Nat := #[]
      for j in [:count] do
        let p2p := mask.testBit j
        let size := if p2p then 16 + 8*((j+count)%7) else 0
        let outer := size+16+8*(j%3)
        words := words.push outer |>.push (if p2p then 8 else 2^64-1)
        if p2p then
          for off in [:size/8] do expected := expected.push ((words.size + off)*8)
          words := words.push size
        words := words ++ Array.replicate (outer/8 - (if p2p then 3 else 2)) 0
      if words.size * 8 != bytes then throw (IO.userError s!"wrong extent at {i}")
      let m : Memory := fun p =>
        let q := p.toNat
        let w := if q/8 == 512 then bytes else if q/8 == 513 then added else words[q/8]?.getD 0
        BitVec.ofNat 8 (w >>> (8*(q%8)))
      for preset in [Lantern.Models.Preset.mainnet, .minimal] do
        let a : NodeP2pAppend.Args := ⟨preset,0,4096,8192,bytes,added,used,24+used+free⟩
        if NodeP2pAppend.ref m a != expected.toList || expected.size*8 != added ||
            decide (NodeP2pAppend.Enough a) != decide (added ≤ free) then
          throw (IO.userError s!"wrong P2P append at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB P2P appends on both presets"
  return 0
