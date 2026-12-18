import LanternReference.OnTick

open Lantern.Reference Lantern.Models Lantern.Reference.OnTick
private def put64 (m : Memory) (a v : Nat) : Memory :=
  fun p => if a ≤ p.toNat ∧ p.toNat < a+8 then
    BitVec.ofNat 8 (v >>> (8*(p.toNat-a))) else m p

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 128 then throw (IO.userError "wrong vector count")
  for row in rows do
    let some [g,o,t,d,j,f,uj,uf,v₁,b₁,j₁,f₁,v₂,b₂,j₂,f₂] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad vector")
    for preset in [Preset.minimal,.mainnet] do
      for fork in allForks do
        let fields : List (Nat × Nat) := [(0,2224),(8,o),(16,g),(24,j),(64,f),(104,uj),
          (144,uf),(416,d),(4096,t)]
        let m := fields.foldl (fun m (p,v) => put64 m p v) (fun (p : Address) => p.toNat.toUInt8.toBitVec)
        let a : Args := ⟨preset,fork,0,4096,8192,2224⟩
        let (ver,boost,left,right) := if preset == .mainnet then (v₁,b₁,j₁,f₁) else (v₂,b₂,j₂,f₂)
        let s := projected m a
        let ok := match ref m a with
          | .error (.arith (.underflow ..)) => ver == 4
          | .error _ => false
          | .ok y =>
            ver == 0 && y.timeMs.toNat == t &&
            y.proposerBoostRoot == (if boost == 1 then Vector.replicate 32 0 else s.proposerBoostRoot) &&
            y.justifiedCheckpoint == (if left == 1 then s.unrealizedJustifiedCheckpoint else s.justifiedCheckpoint) &&
            y.finalizedCheckpoint == (if right == 1 then s.unrealizedFinalizedCheckpoint else s.finalizedCheckpoint)
        if !ok then throw (IO.userError s!"wrong clock result in {row}")
  IO.println s!"checked {16 * rows.length} ETHLIB clock cases"
  return 0
