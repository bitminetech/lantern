import EthLib.Consensus.Containers.Misc
import LanternReference.SeenSize

namespace Lantern.Reference.ConsensusEquality

open Lantern.Models Lantern.Contract

structure Args where
  preset : Preset
  fork : Fork
  left : Nat
  right : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.left, a.right, a.out]

structure Entry (size : Nat) (_ : Memory) (a : Args) : Prop where
  leftAligned : a.left % 8 = 0
  rightAligned : a.right % 8 = 0
  outAligned : a.out % 8 = 0
  leftFit : Fits a.left size
  rightFit : Fits a.right size
  outFits : Fits a.out 8
  apartLeft : Apart a.out 8 a.left size
  apartRight : Apart a.out 8 a.right size

def root (m : Memory) (p : Nat) : EthLib.Consensus.Root :=
  Vector.ofFn fun i => byteAt m (p + i.val)

def scalar (m : Memory) (p : Nat) : UInt64 :=
  UInt64.ofNat (SeenSize.ethRead m p 8)

def words (m : Memory) (l r : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (u64At m l = u64At m r) && words m (l+8) (r+8) n

private def Same (m : Memory) (l r n : Nat) :=
  ∀ j < n, byteAt m (l+j) = byteAt m (r+j)

private theorem read_same (m : Memory) (l r n : Nat) :
    readLE m l n = readLE m r n ↔ Same m l r n := by
  induction n generalizing l r with
  | zero => simp [Same,readLE]
  | succ n ih =>
    rw [readLE, readLE]
    have hl : (byteAt m l).toNat < 256 := (byteAt m l).toBitVec.isLt
    have hr : (byteAt m r).toNat < 256 := (byteAt m r).toBitVec.isLt
    constructor
    · intro h j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        exact UInt8.toNat_inj.mp (by omega)
      | succ i =>
        have hit := (ih (l+1) (r+1)).mp (by omega) i (by omega)
        simpa only [Nat.add_assoc,Nat.add_comm 1] using hit
    · intro h
      have head : byteAt m l = byteAt m r := by simpa using h 0 (by omega)
      have tail : Same m (l+1) (r+1) n := by
        intro i hi
        simpa only [Nat.add_assoc,Nat.add_comm 1] using h (i+1) (by omega)
      rw [head,(ih _ _).mpr tail]

private theorem same_words (m : Memory) (l r n : Nat) :
    Same m l r (8*n) ↔ words m l r n = true := by
  induction n generalizing l r with
  | zero => simp [Same,words]
  | succ n ih =>
    rw [words,Bool.and_eq_true,decide_eq_true_eq,u64At,u64At,read_same,← ih]
    constructor
    · intro h
      refine ⟨fun j hj => h j (by omega),?_⟩
      intro j hj
      simpa only [Nat.add_assoc] using h (8+j) (by omega)
    · rintro ⟨head,tail⟩ j hj
      by_cases small : j < 8
      · exact head j small
      · have hit := tail (j-8) (by omega)
        simpa only [Nat.add_assoc,Nat.add_sub_of_le (by omega : 8 ≤ j)] using hit

theorem root_eq (m : Memory) (l r : Nat) :
    root m l = root m r ↔ words m l r 4 = true := by
  rw [← same_words]
  constructor
  · intro h j hj
    have v := congrArg (fun x : Vector UInt8 32 => x[j]'hj) h
    simpa [root] using v
  · intro h
    apply Vector.ext
    intro j hj
    simpa [root] using h j hj

theorem scalar_eq (m : Memory) (l r : Nat) :
    scalar m l = scalar m r ↔ u64At m l = u64At m r := by
  rw [scalar,scalar,← UInt64.toNat_inj,SeenSize.ethRead_eq,SeenSize.ethRead_eq]
  change (UInt64.ofNat (u64At m l)).toNat = (UInt64.ofNat (u64At m r)).toNat ↔ _
  rw [UInt64.toNat_ofNat_of_lt' (SeenSize.u64At_lt m l),
    UInt64.toNat_ofNat_of_lt' (SeenSize.u64At_lt m r)]

end Lantern.Reference.ConsensusEquality
