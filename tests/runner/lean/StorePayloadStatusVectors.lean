import LanternReference.StorePayloadStatus

open Lantern.Models Lantern.Reference Lantern.Reference.StorePayloadStatus

private def component (x i : Nat) := (x >>> (8*i)) % 256

private def memory (a : Args) (i answer links initial : Nat) : Memory := fun q =>
  let p := q.toNat
  let d := p - start
  let k := d / stride a.preset
  let off := d % stride a.preset
  let link := component links k
  let word :=
    if p < 8 then a.extent else if p / 8 = 33 then start else if p / 8 = 34 then a.size
    else if p / 8 = a.node / 8 then i else if p / 8 = a.slot / 8 then answer
    else if off / 8 = 26 then component initial k
    else if off / 8 = 33 then if link = 0 then missing else link-1 else 0
  BitVec.ofNat 8 (word >>> (8*(p%8)))

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected payload status CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1062 then throw (IO.userError "wrong vector count")
  for (row, num) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [n, i, answer, links, initial, code, expected] =>
      for preset in [Preset.mainnet, .minimal] do
        let a : Args := ⟨preset, .gloas, 0, 4096, 4104, 4112, start+n*stride preset, n⟩
        let m := memory a i answer links initial
        if verdict m a != code then throw (IO.userError s!"wrong verdict at {num}")
        let final := ref m a
        for j in [:n] do
          if final j != component expected j then throw (IO.userError s!"wrong row {j} at {num}")
    | _ => throw (IO.userError s!"malformed vector {num}")
  IO.println s!"checked {rows.length} ETHLIB optimistic sync projection vectors for both presets"
  return 0
