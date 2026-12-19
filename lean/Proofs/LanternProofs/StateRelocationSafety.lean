import LanternProofs.StateRelocationRun

namespace Lantern.Proofs.BeaconStateCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Part Cursor required tableBytes spaceAtLeast lower cap byteIn)

set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

variable {m b c d : Memory} {a : Args} {pos i j k n h p : Nat} {z : Part} {rs : List Part}

variable {isa : Isa} {src dst len w : Nat} {ns : List Nat}
open StateCopySize (Scan)

structure Grant (a : Args) (wr : Bool) (p n : Nat) : Prop where
  fits : Fits p n
  inside : ∀ q, Within p n q → if wr then Writable a q else Readable a q

def Permit (a : Args) : Touch → Prop
  | .none => True
  | .read p => Grant a false p 8
  | .write p => Grant a true p 8
  | .byte wr p => Grant a wr p 1
  | .pair wr p => Grant a wr p 32
  | .repeatMove src dst len => Grant a false src len ∧ Grant a true dst len

def Safe (a : Args) (xs : List Tick) := ∀ x ∈ xs, Permit a x.2

theorem Safe.join {xs ys : List Tick} (u : Safe a xs) (v : Safe a ys) : Safe a (xs++ys) :=
  fun x hx => (List.mem_append.mp hx).elim (u x) (v x)

theorem promote (g : StateCopySize.Grant a.plan false p) :
    Grant a false p 8 := ⟨g.fits,fun q h => .inl (g.inside q h)⟩

theorem header (he : Entry m a) : Grant a false a.out 8 :=
  ⟨he.layout.sizeFit,fun _ h => .inr h⟩

theorem dest (v : Transfer a src dst len) (he : Entry m a)
    (lo : dst ≤ p) (hi : p+n ≤ dst+len) : Grant a true p n := by
  have := v.dest
  have := v.endPos
  have := he.outFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,fun q hq => ?_⟩
  change Writable a q
  unfold Writable Within at *
  omega

theorem source (v : Transfer a src dst len) (he : Entry m a)
    (lo : src ≤ p) (hi : p+n ≤ src+len) : Grant a false p n := by
  have := v.source
  have := v.limit
  have hs : a.state + a.extent ≤ 2^64 := he.layout.stateFit
  refine ⟨by unfold Fits;omega,fun q hq => .inl (.inl ?_)⟩
  unfold Within at *
  omega

theorem repSafe (v : Transfer a src dst len) (he : Entry m a) :
    Grant a false src len ∧ Grant a true dst len :=
  ⟨source v he (Nat.le_refl _) (Nat.le_refl _),dest v he (Nat.le_refl _) (Nat.le_refl _)⟩

theorem bulkSafe (v : Transfer a src dst len) (he : Entry m a) (hi : i+chunk isa ≤ len) :
    Safe a (bulk src dst i isa) := by
  cases isa <;> simp [chunk] at hi <;> simp [Safe,bulk,Permit] <;>
    repeat' first | apply And.intro | exact source v he (by omega) (by omega) | exact dest v he (by omega) (by omega)

theorem wordSafe (v : Transfer a src dst len) (he : Entry m a) (hi : i+8 ≤ len) :
    Safe a (word src dst i isa) := by
  cases isa <;> simp [Safe,word,Permit] <;>
    exact ⟨source v he (by omega) (by omega),dest v he (by omega) (by omega)⟩

theorem byteSafe (v : Transfer a src dst len) (he : Entry m a) (hi : i+1 ≤ len) :
    Safe a (byteStep src dst i isa) := by
  cases isa <;> simp [Safe,byteStep,Permit] <;>
    exact ⟨source v he (by omega) (by omega),dest v he (by omega) (by omega)⟩

theorem seriesSafe {f : Nat → List Tick} (ok : ∀ {j}, j+w ≤ len → Safe a (f j))
    (hi : i + n*w ≤ len) : Safe a (series f w i n) := by
  induction n generalizing i with
  | zero => simp [Safe,series]
  | succ k ih =>
    rw [Nat.succ_mul] at hi
    exact (ok (by omega)).join (ih (by omega))

theorem loopSafe (v : Transfer a src dst len) (he : Entry m a) :
    Safe a (copyLoop isa src dst len) := by
  unfold copyLoop
  dsimp only
  have pieces : len/chunk isa*chunk isa + len%chunk isa/8*8 + len%8 = len := by
    cases isa <;> simp only [chunk] <;> omega
  refine Safe.join ?_ (by split <;> simp [Safe,Permit])
  apply Safe.join
  · apply Safe.join
    · apply Safe.join
      · apply Safe.join
        · apply Safe.join
          · split <;> simp [Safe,Permit]
          exact seriesSafe (fun h => bulkSafe v he h) (by omega)
        split <;> simp [Safe,Permit]
      exact seriesSafe (fun h => wordSafe v he h) (by omega)
    split <;> simp [Safe,Permit]
  all_goals first | exact seriesSafe (fun h => byteSafe v he h) (by omega) | split <;> simp [Safe,Permit]

end Lantern.Proofs.BeaconStateCopy
