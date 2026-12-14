import LanternReference.SeenAddRoot

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected SeenRoot CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1056 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [roots, count, pattern, expected] =>
      if roots != #[112,120,256,504][i%4]! || count != #[0,1,7,24][(i/4)%4]! || pattern != i then
        throw (IO.userError s!"unexpected append case at {i}")
      let row := fun j : Nat =>
        if i < 1024 then (if i / 8 == j then 2^(i%8) else 0)
        else ((i-1024)*17 + j*53) % 256
      let m : Memory := fun p =>
        let q := p.toNat
        if q ≥ 4096 then BitVec.ofNat 8 (row (q-4096))
        else
          let w := if q/8 == 7 then roots + (count+1)*128 else if q/8 == 12 then roots
            else if q/8 == 13 then count else 0
          BitVec.ofNat 8 (w >>> (8*(q%8)))
      for preset in [Lantern.Models.Preset.mainnet, .minimal] do
        let (next, chunks) := SeenAddRoot.ref m ⟨preset, 0, 4096, roots + (count+1)*128, roots, count⟩
        if next != expected then throw (IO.userError s!"wrong count at {i}")
        for j in [:16] do
          let chunk := chunks ⟨j%16, by omega⟩
          for k in [:8] do
            if chunk[k]!.toNat != row (j*8+k) then throw (IO.userError s!"wrong row at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB SeenRoot appends on both presets"
  return 0
