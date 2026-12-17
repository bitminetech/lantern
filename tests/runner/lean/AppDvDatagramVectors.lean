import LanternReference.AppDvDatagram

open Lantern.Reference Lantern.Reference.AppDvDatagram

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected datagram CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 5760 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [kind, sock, size, used, free, outcome] =>
      let bytes := if kind == 24 then 64+padded size else 16
      let m : Memory := fun p =>
        let q := p.toNat
        let b := if q/8 == 3 then 6 else if q/8 == 4 then 65521 else size
        BitVec.ofNat 8 (if q ≥ 40 && q/8 != 7 then q*83+size else b >>> (8*(q%8)))
      for preset in [Lantern.Models.Preset.mainnet, .minimal] do
        let a : Args := ⟨preset,0,4096,8192,16384,bytes,kind,sock,42,size,24+used+free,used⟩
        let code := if ¬Enough a then 2 else if Routed a then 1 else 0
        if outcome != code then throw (IO.userError s!"wrong routing at {i}")
        if Wanted a ∧ Room a then
          if words a * 8 + 8 != bytes || word m a 0 != record a || word m a 1 != 1 ||
              word m a 2 != 65521 || word m a 3 != 6 || word m a 6 != size then
            throw (IO.userError s!"wrong endpoint or length at {i}")
          for j in [4:words a] do
            if word m a j != u64At m (40+(j-4)*8) then
              throw (IO.userError s!"wrong datagram word at {i}, {j}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB datagram cases on both presets"
  return 0
