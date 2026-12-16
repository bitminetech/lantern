import LanternReference.CheckpointIs

namespace Lantern.Reference.CheckpointIs
open Lantern.Models Lantern.Contract
export Ancestor (Shape shapeBytes Write aligned)

theorem bounds {m : Memory} {a : Args} (he : Entry m a) {i : Nat} (hi : i < a.size) :
    offset a i + 264 ≤ a.extent := by
  have h := Nat.mul_le_mul_right (stride a.preset) hi
  rw [Nat.succ_mul] at h
  have lo : 264 ≤ stride a.preset := by cases a.preset <;> decide
  have cap := he.room
  unfold offset start at cap ⊢
  omega

theorem sizeBound {m : Memory} {a : Args} (he : Entry m a) : a.size < 2^64 := by
  have lo : 1 ≤ stride a.preset := by cases a.preset <;> decide
  have h := Nat.mul_le_mul_left a.size lo
  have cap := he.room
  have fit := he.storeFit
  unfold Fits at fit
  unfold offset start at cap
  omega

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q


def walk (m : Memory) (a : Args) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, i =>
    if height m a i ≤ scaled m a then some i
    else if parent m a i = missing then none
    else walk m a n (parent m a i)

def answer (m : Memory) (a : Args) := walk m a a.size (index m a)

theorem success {m : Memory} {a : Args} (ok : high m a = 0) :
    ref m a = match answer m a with
      | none => (33, none)
      | some i => (0, some (matchesRoot m a i)) := by
  obtain ⟨slot,hs,eq⟩ := CheckpointBlock.under ok
  have same (n i p : Nat) :
      (CheckpointBlock.visit m a slot n i p).map Prod.fst = walk m a n i := by
    induction n generalizing i p with
    | zero => rfl
    | succ n ih =>
      rw [CheckpointBlock.visit,walk,eq]
      split
      · rfl
      split
      · rfl
      exact ih _ _
  unfold ref CheckpointBlock.ref answer
  rw [hs, ← same _ _ 2]
  simp only [Except.map]
  cases CheckpointBlock.visit m a slot a.size (index m a) 2 with
  | none => rfl
  | some x => cases x; rfl

theorem overflow {m : Memory} {a : Args} (bad : high m a ≠ 0) : ref m a = (4, none) := by
  have eq := CheckpointBlock.checked m a
  rw [ite_eq_right bad] at eq
  unfold ref CheckpointBlock.ref
  cases raw : CheckpointBlock.raw m a with
  | error => rfl
  | ok => simp [raw] at eq

theorem postError {m : Memory} {a : Args} {s : Nat} (he : Entry m a)
    (h : ref m a = (s,none)) : Post m a s m := by
  exact ⟨⟨by rw [h],by simp [h],fun _ _ _ => rfl,agrees he⟩,fun _ _ => rfl⟩

theorem flagBound (m : Memory) (a : Args) (i : Nat) : matchesRoot m a i ≤ 1 := by
  unfold matchesRoot; split <;> decide

theorem postHit {m f : Memory} {a : Args} {i : Nat} (he : Entry m a)
    (h : ref m a = (0,some (matchesRoot m a i))) (w : Write m a.out (matchesRoot m a i) f) :
    Post m a 0 f := by
  refine ⟨⟨by rw [h],?_,fun bad => (bad rfl).elim,agrees he⟩,w.frame⟩
  intro v hv
  rw [h] at hv
  cases Option.some.inj hv
  exact ⟨flagBound ..,w.holds⟩

def diff (m : Memory) (a : Args) (i off : Nat) :=
  addr (u64At m (row a i + off)) ^^^ addr (u64At m (a.slot + (off+8)))

def mask (m : Memory) (a : Args) (i : Nat) :=
  diff m a i 0 ||| diff m a i 8 ||| diff m a i 16 ||| diff m a i 24

private theorem orZero (x y : BitVec 64) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := BitVec.or_eq_zero_iff
private theorem xorZero (x y : BitVec 64) : x ^^^ y = 0 ↔ x = y := BitVec.xor_eq_zero_iff

private theorem same (m : Memory) (p q : Nat) :
    addr (u64At m p) = addr (u64At m q) ↔ u64At m p = u64At m q := by
  constructor
  · intro h
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m _)] using congrArg BitVec.toNat h
  · exact congrArg addr

theorem maskEq (m : Memory) (a : Args) (i : Nat) :
    mask m a i = 0 ↔ root m a i = ConsensusEquality.root m (a.slot+8) := by
  change _ ↔ ConsensusEquality.root m (row a i) = _
  rw [ConsensusEquality.root_eq]
  simp only [mask,diff,orZero,xorZero,same,ConsensusEquality.words,Nat.add_assoc,Nat.add_zero,
    Bool.and_eq_true,decide_eq_true_eq,and_true,and_assoc]

theorem flag (m : Memory) (a : Args) (i : Nat) :
    (if mask m a i = 0 then (1#64) else 0) = addr (matchesRoot m a i) := by
  simp only [matchesRoot,maskEq]; split <;> rfl

end Lantern.Reference.CheckpointIs
