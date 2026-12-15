import LanternReference.NodeRewardEntry

open Lantern.Reference Lantern.Models Lantern.Reference.NodeRewardEntry

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected reward CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 3083 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    match (row.splitOn ",").mapM String.toNat? with
    | some [n, index, len, fill, dup, count, status, expected] =>
      let cases : Array (Nat × Nat) := #[(n,n+1),(n,n),(0,0),(n/2,0),(2^64-1,514)]
      if (k < 2570 && (n != k/5 || dup != 0 || (index,len) != cases[k%5]! || fill != n%256)) ||
         (k ≥ 2570 && (n != k-2569 || dup != 1 || index != 0 || len != 0 || fill != 255)) then
        throw (IO.userError s!"unexpected case {k}")
      let m : Memory := fun p =>
        let x := p.toNat
        let byte (v : Nat) := BitVec.ofNat 8 (v >>> (8*(x%8)))
        if x ≥ 16408 then byte (2^64-1-(x-16408)/8)
        else if x ≥ 16400 then byte n
        else if x ≥ 16392 then byte len
        else if x ≥ 16384 then byte index
        else if x%24 < 8 && x/24 < n then byte (if dup == 1 then 0 else x/24)
        else BitVec.ofNat 8 fill
      for preset in [Preset.mainnet,Preset.minimal] do
        if n ≤ PubkeyCacheSize.syncCommitteeSize preset + 1 then
          let a : Args := ⟨preset,0,16384,16408,24576,n,len⟩
          let i := ref m a
          let bad := i == n && !decide (valid m a)
          if expected != i || status != (if bad then invalid else 0) ||
             count != (if !bad && i == n then n+1 else n) ||
             (!bad && i == n && (balance m a).toNat != 2^64-1-index) then
            throw (IO.userError s!"ETHLIB reward lookup mismatch at {k}")
    | _ => throw (IO.userError s!"malformed vector {k}")
  IO.println s!"checked {rows.length} reward lookups against ETHLIB types and preset limits"
  return 0
