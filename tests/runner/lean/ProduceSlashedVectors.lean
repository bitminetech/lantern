import LanternReference.ProduceSlashed

open Lantern.Reference Lantern.Reference.ProduceSlashed

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected draft CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 512 then throw (IO.userError "wrong vector count")
  for (row, k) in rows.zipIdx do
    let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
    let v := fields.toArray
    let bad := IO.userError s!"invalid draft {k}"
    if v.size < 5 || v[1]! != 8*(v.size-5) || v[2]! > 16 || v.any (· ≥ 2^64) then throw bad
    let mut rs := #[]
    let mut i := 5
    let mut seen := false
    let mut called := false
    for _ in [:v[2]!] do
      if i + 2 > v.size then throw bad
      let tag := v[i]!
      let n := v[i+1]!
      let endPos := i + 2 + (n+7)/8
      if endPos > v.size || (tag == 5 && n < 16) then throw bad
      let mut r : Record := ⟨tag,n,0,[],[]⟩
      if tag == 5 then r := { r with proposer := UInt64.ofNat v[i+3]! }
      if tag == 6 then
        if !seen then called := true
        if n < 464 || n%8 != 0 || v[i+2]!%2^32 != 8 then throw bad
        let mid := v[i+2]!/2^32
        if mid < 236 || mid%8 != 4 || mid+228 > n then throw bad
        let word := fun p => v[i+2+p/8]! >>> (8*(p%8))
        if word 8 % 2^32 != 228 || word mid % 2^32 != 228 then throw bad
        let atIndex := fun p => UInt64.ofNat (word p ||| (v[i+3+p/8]! <<< 32))
        let left := (List.range ((mid-236)/8)).map fun j => atIndex (236+8*j)
        let right := (List.range ((n-mid-228)/8)).map fun j => UInt64.ofNat (word (mid+228+8*j))
        r := { r with first := left, second := right }
      seen := seen || hit (UInt64.ofNat v[0]!) r
      rs := rs.push r
      i := endPos
    let a : Args := ⟨0,16,8,16384,UInt64.ofNat v[0]!,rs.toList⟩
    if i != v.size || used a.draft != v[1]! || ref a != v[3]! || called.toNat != v[4]! then
      throw (IO.userError s!"draft membership mismatch {k}")
  IO.println s!"checked {rows.length} slashing drafts"
  return 0
