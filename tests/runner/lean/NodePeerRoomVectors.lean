import LanternReference.NodePeerRoom

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected peer room CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1024 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [start, peers, stop, dialing, status, slots, available, used] =>
      if start > stop || stop ≥ 2^64 || peers + dialing ≥ 2^64 || status != Status.OK then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let field := match p.toNat / 8 with
          | 15 => start
          | 16 => peers
          | 17 => stop
          | 54 => dialing
          | _ => 0
        BitVec.ofNat 8 (field >>> (8 * (p.toNat % 8)))
      for preset in [Lantern.Models.Preset.mainnet, .minimal] do
        if NodePeerRoom.ref m ⟨preset, 0, 440⟩ != (slots, available, used) then
          throw (IO.userError s!"ETHLIB peer room mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB peer room vectors on both presets"
  return 0
