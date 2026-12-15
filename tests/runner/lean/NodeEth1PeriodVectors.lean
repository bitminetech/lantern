import LanternReference.NodeEth1Period

open Lantern.Reference Lantern.Models

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected voting period CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2288 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [slot, duration, genesis, mainnet, main_status, minimal, min_status] =>
      if slot ≥ 2^64 || duration ≥ 2^64 || genesis ≥ 2^64 then
        throw (IO.userError s!"invalid input {k}")
      let m : Memory := fun p =>
        let x := if p.toNat < 8 then slot else if p.toNat < 16 then duration else genesis
        BitVec.ofNat 8 (x >>> (8*(p.toNat%8)))
      for (preset, expected, status) in [(Preset.mainnet,mainnet,main_status),
                                          (Preset.minimal,minimal,min_status)] do
        let a : NodeEth1Period.Args := ⟨preset,0,8,16,24⟩
        match NodeEth1Period.ref m a with
        | .ok v => if status != 0 || v.toNat != expected then throw (IO.userError s!"time {k}")
        | .error .overflow => if status != 4 then throw (IO.userError s!"overflow {k}")
        | .error _ => throw (IO.userError s!"unexpected error {k}")
    | _ => throw (IO.userError s!"malformed vector {k}")
  IO.println s!"checked {rows.length} voting periods for both presets"
  return 0
