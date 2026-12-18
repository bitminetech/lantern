import LanternReference.NodeBodyItem

open Lantern.Reference Lantern.Reference.NodeBodyItem

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected vector file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 16384 then throw (IO.userError "wrong vector count")
  for (row,i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [s,n,msg,body,field,start,stop,v0,v1,v2,v3,idx,status,c,p,len] =>
      let dir := s + msg + body + 204 + field
      let base := s + msg + body + start
      let m : Memory := fun q =>
        let off := q.toNat
        let byte (value j : Nat) := BitVec.ofNat 8 (value >>> (8*j))
        if off < 8 then byte (s + ((n+7)/8)*8) off
        else if off < 16 then byte s (off-8)
        else if off < 24 then byte n (off-16)
        else if 4096 ≤ off && off < 4104 then byte field (off-4096)
        else if 4104 ≤ off && off < 4112 then byte idx (off-4104)
        else if s ≤ off && off < s+4 then byte msg (off-s)
        else if s+msg+80 ≤ off && off < s+msg+84 then byte body (off-(s+msg+80))
        else if dir ≤ off && off < dir+4 then byte start (off-dir)
        else if dir+4 ≤ off && off < dir+8 then byte stop (off-(dir+4))
        else if base ≤ off && off < base+16 then
          byte ([v0,v1,v2,v3][(off-base)/4]?.getD 0) ((off-base)%4)
        else 0x6d
      for preset in [Lantern.Models.Preset.mainnet,.minimal] do
        let a : Args := ⟨preset,0,4096,8192⟩
        let expected := if status == 0 then some (c,p,len) else none
        unless (status == 0 || status == failure) && ref m a == expected do
          throw (IO.userError s!"wrong item at row {i}")
    | _ => throw (IO.userError s!"malformed row {i}")
  IO.println "16384 body-item vectors match the reference for both presets"
  return 0
