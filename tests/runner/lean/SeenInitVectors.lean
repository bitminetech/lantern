import LanternReference.SeenInit

open Lantern.Reference

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected SeenInit CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 2775 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [keys,bits,blocks,headers,roots,extent,status,need] =>
      let a : SeenInit.Args := ⟨.mainnet,0,40,extent,keys,bits,blocks,headers,roots⟩
      let size := match SeenInit.checked a with
                  | .error _ => 0
                  | .ok value => value.toNat
      if [keys,bits,blocks,headers,roots].any (· >= 2^64) || extent < 8 || extent > 4096 ||
          SeenInit.outcome a != status || size != need then
        throw (IO.userError s!"ETHLIB size or status mismatch at {i}")
      let count := SeenSize.indexSlots keys
      let k := 112 + (4*count+7)/8*8
      let b := k + 32*keys
      let c := b + 320*bits
      let r := c + 48*blocks
      let h := r + 128*roots
      if status == 0 && ((List.range 13).map (fun j => SeenInit.headerWord a (8+8*j)) !=
          [k,0,b,0,c,0,h,0,0,112,count,r,0] || h + headers != need) then
        throw (IO.userError s!"Seen layout mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB SeenInit vectors"
  return 0
