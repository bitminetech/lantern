import LanternReference.SeenAddBlock

open Lantern.Reference Lantern.Reference.SeenAddBlock

def main (argv : List String) : IO UInt32 := do
  let [path] := argv | throw (IO.userError "expected seen block CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 1636 then throw (IO.userError "wrong vector count")
  for (line, i) in rows.zipIdx do
    match (line.splitOn ",").mapM String.toNat? with
    | some [n, first, bit, blocks, roots, payload, slot, status] =>
      let k := i/4
      if n > 16 || first > n || bit ≥ 256 || blocks != 112 + bit%4*8 ||
          roots != blocks + (n+i/2%2)*48 + i%2*40 || payload ≥ 2^64 || slot ≥ 2^64 ||
          (if k < 153 then n*(n+1)/2 + first != k || bit != (n*17+first)%256
           else n != 2 || first != 1 || bit != k-153) then
        throw (IO.userError s!"invalid vector {i}")
      let m : Memory := fun p =>
        let x := p.toNat
        let tablePos := x - blocks
        let r := tablePos / 48
        let j := if x ≥ 4096 then x - 4096 else tablePos % 48
        let delta := (bit + r*19)%256
        let key := j*71 + n*37 + bit
        let byte := if x ≥ 4136 then slot >>> (8*(x-4136))
          else if x ≥ 4128 then payload >>> (8*(x-4128))
          else if x ≥ 4096 then key
          else if x ≥ blocks then
            if j ≥ 32 then 0x5a else if r < first && j = delta/8 then key ^^^ (1 <<< (delta%8)) else key
          else if 40 ≤ x && x < 48 then blocks >>> (8*(x-40))
          else if 48 ≤ x && x < 56 then n >>> (8*(x-48))
          else if 96 ≤ x && x < 104 then roots >>> (8*(x-96))
          else 0xa7
        BitVec.ofNat 8 byte
      let a : Args := ⟨.mainnet, 0, 4096, 4128, 4136, roots, blocks, n, roots⟩
      if found m a != (if first = n then missing else first) then
        throw (IO.userError s!"lookup mismatch {i}")
      match ref m a with
      | none =>
        if status != Status.BUFFER_TOO_SMALL then throw (IO.userError s!"capacity mismatch {i}")
      | some (p, b) =>
        if status != Status.OK || p != blocks + 48*first || b.payload != payload ||
            b.slot != slot || b.root != ConsensusEquality.root m 4096 then
          throw (IO.userError s!"update mismatch {i}")
    | _ => throw (IO.userError s!"malformed vector {i}")
  IO.println s!"checked {rows.length} ETHLIB seen block vectors"
  return 0
