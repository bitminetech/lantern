import LanternReference.ShuffledPermutation

open Lantern.Reference

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let lines ← IO.FS.lines path
  unless lines.size = 32 do throw (IO.userError "wrong vector count")
  for line in lines do
    let some data := (line.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad row")
    unless data.length = 5192 && data.all (· < 256) do throw (IO.userError "bad byte")
    let bytes := data.toArray
    let m : Memory := fun p => BitVec.ofNat 8 (bytes[p.toNat]?.getD 0)
    let n := u64At m 0
    for (preset, off) in [(Lantern.Models.Preset.mainnet,56), (.minimal,2624)] do
      let a : ShuffledPermutation.Args := ⟨preset,0,8,40,48,u64At m 40,u64At m 48⟩
      let status := u64At m off
      if n ≤ 2^40 && (a.workBytes < 8+32*ShuffledPermutation.buckets n || a.outBytes < 24+8*n) then
        unless status = Status.BUFFER_TOO_SMALL do throw (IO.userError "capacity")
      else
        match ShuffledPermutation.reference m a with
        | .ok xs =>
          unless status = Status.OK && xs.size = n do throw (IO.userError "size")
          for i in [:xs.size] do
            unless xs[i]!.toNat = u64At m (off+8+8*i) do throw (IO.userError "wrong shuffled position")
        | .error (.countTooLarge ..) =>
          unless status = Status.INVALID_SHUFFLED_INDEX do throw (IO.userError "count")
        | .error _ => throw (IO.userError "unexpected shuffle error")
  IO.println "checked 64 ETHLIB permutation and capacity cases"
