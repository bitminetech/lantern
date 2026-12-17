import LanternReference.SigFindIndexed

open Lantern.Reference Lantern.Reference.SigFindIndexed

open Lantern.Reference.SigFind (Row missing)

def checkCase (i keys n first fault status expected : Nat) : Bool := Id.run do
  if keys > 4 || n > 8 || first > n || status != Status.OK then return false
  if i < 1350 then
    if keys != i/270 || n*(n+1)/2 + first != i%270/6 ||
        [0,1023,1023+384*keys,2560,2561,2562][i%6]? != some fault then return false
  else if keys != 2 || n != 2 || first != 1 || fault != i-1350 then return false
  let size := 168 + 48*keys
  let extra := if fault = 2561 then 48 else 0
  let before := first * (size + extra)
  let used := before + (n-first)*size
  let rows : List Row := (List.range n).map fun j =>
    ⟨0,if j < first && fault = 2561 then keys+1 else keys,[]⟩
  let m : Memory := fun p =>
    let q := p.toNat
    let data := fun j => (j * 71 + n * 37 + fault)%256
    let off := q - 16
    let row := if off < before then off / (size+extra) else first + (off-before)/size
    let j := if off < before then off % (size+extra) else (off-before)%size
    let k := j-40
    let v := if q ≥ 12288 then
        let slot := (q-12288)/128
        let part := (q-12288)%128
        let pos := (5*(slot+1))%7
        if pos < keys && part < 48 then data (128+48*pos+part) else 84
      else if q ≥ 8192 then ((6 + 3*((q-8192)/8))%7) >>> (8*(q%8))
      else if q ≥ 4104 then data (q-4104)
      else if q ≥ 4096 then keys >>> (8*(q-4096))
      else if q < 16 then used >>> (8*(q%8))
      else if j < 8 then
        (if row < first && fault = 2560 then 2 else
          if row < first && fault = 2562 then missing else row%2) >>> (8*j)
      else if j < 16 then (if row < first && fault = 2561 then keys+1 else keys) >>> (8*(j-8))
      else if j < 40 then 89
      else if j ≥ size then 0
      else if row < first && fault < 2560 && k = fault/8 then data k ^^^ (1 <<< (fault%8))
      else data k
    BitVec.ofNat 8 v
  return ref m ⟨.mainnet,0,4096,8192,12288,16384,rows,7,List.replicate keys ⟨0,[]⟩,[]⟩ == expected

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected signature cache lookup CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3142 then throw (IO.userError "wrong vector count")
  for (row, i) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [keys,n,first,fault,status,expected] =>
      unless checkCase i keys n first fault status expected do
        throw (IO.userError s!"signature lookup mismatch at {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB-decoded indexed signature cache lookup vectors"
  return 0
