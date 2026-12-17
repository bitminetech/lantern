import LanternReference.SetOrAppendList

open EthLib.Consensus EthLib.Serialization.Ssz

private def compareUpdate (n pos size : Nat) : Bool :=
  let list : ForkList .glamsterdam .glamsterdam Nat (2^40) none :=
    ⟨Array.range n,by rfl⟩
  match setOrAppendList list (UInt64.ofNat pos) n with
  | .error _ => false
  | .ok updated =>
    updated.data.size == size &&
    (Array.range size).all fun j => updated.data[j]? == some (if j == pos then n else j)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected CSV")
  let lines ← IO.FS.lines path
  unless lines.size = 480 do throw (IO.userError "unexpected number of cases")
  for line in lines do
    let [some w,some n,some i,some last,some capacity,some status,some sz] :=
        (line.splitOn ",").map String.toNat? | throw (IO.userError "bad vector")
    unless i ≤ n && n ≤ 8 && last ≤ 1 && capacity % 8 == 0 && w*n ≤ capacity do
      throw (IO.userError "invalid layout")
    let logical := n + (if i == n then 1 else 0)
    let short := decide (logical*w > capacity)
    unless compareUpdate n i logical && status == (if short then 1 else 0) &&
        sz == (if short then n else logical) do
      throw (IO.userError s!"failed update {line}")
  IO.println "checked 480 ETHLIB list updates"
