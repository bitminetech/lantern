import LanternReference.ViableLeaf
import LanternProofs.CheckpointIs

namespace Lantern.Reference.ViableLeaf
open Lantern.Models Lantern.Contract
export Ancestor (Shape shapeBytes Write aligned)
export CheckpointIs (walk answer diff mask maskEq flag)
set_option maxHeartbeats 800000

variable {m : Memory} {a : Args}

theorem bounds (he : Entry m a) {i : Nat} (hi : i < a.size) :
    offset a i + 264 ≤ a.extent := CheckpointIs.bounds he.toEntry hi

theorem sizeBound (he : Entry m a) : a.size < 2^64 := CheckpointIs.sizeBound he.toEntry

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def gate (m : Memory) (a : Args) := (eligible m a).getD 0

def matchesRoot (m : Memory) (a : Args) (i : Nat) :=
  combine (gate m a) (target m a) (CheckpointIs.matchesRoot m a i)

theorem success (ok : high m a = 0 ∧ eligible m a ≠ none) :
    ref m a = match answer m a with
      | none => (33, none)
      | some i => (0, some (matchesRoot m a i)) := by
  unfold ref matchesRoot gate
  rw [CheckpointIs.success ok.1]
  cases h : eligible m a with
  | none => exact False.elim (ok.2 h)
  | some j => cases answer m a <;> rfl

theorem overflow (bad : high m a ≠ 0) : ref m a = (4, none) := by
  unfold ref
  rw [CheckpointIs.overflow bad]
  cases eligible m a <;> rfl

theorem early (bad : eligible m a = none) : ref m a = (4, none) := by
  rw [ref,bad];rfl

theorem gateBit (m : Memory) (a : Args) : gate m a = 0 ∨ gate m a = 1 := by
  unfold gate
  cases h : eligible m a with
  | none => exact Or.inl rfl
  | some j => exact checkBit h

theorem flagBound (m : Memory) (a : Args) (i : Nat) : matchesRoot m a i ≤ 1 := by
  have := gateBit m a
  unfold matchesRoot combine
  split <;> first | omega | split <;> omega

theorem andFlag (m : Memory) (a : Args) (i : Nat) :
    (if target m a = 0 then addr (gate m a) else addr (CheckpointIs.matchesRoot m a i)) &&&
      addr (gate m a) = addr (matchesRoot m a i) := by
  have b := CheckpointIs.flagBound m a i
  have hb : CheckpointIs.matchesRoot m a i = 0 ∨ CheckpointIs.matchesRoot m a i = 1 := by omega
  unfold matchesRoot combine
  rcases gateBit m a with g | g <;> rcases hb with t | t <;> rw [g,t] <;> split <;> rfl

theorem sourceLt (m : Memory) (a : Args) : source m a < 2^64 := by
  unfold source
  split <;> exact SeenSize.u64At_lt ..

theorem wordNat {n : Nat} (h : n < 2^64) : (addr n).toNat = n :=
  Nat.mod_eq_of_lt h

theorem blockShift (m : Memory) (a : Args) :
    addr (height m a (index m a)) >>> ComputeEpochAtSlot.log2SlotsPerEpoch a.preset = addr (blockEpoch m a) := by
  have h : height m a (index m a) < 2^64 := SeenSize.u64At_lt ..
  rw [blockEpoch,ComputeEpochAtSlot.ref_eq_shift _ _ h,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,
    wordNat h,wordNat (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) h)]

theorem blockLt (m : Memory) (a : Args) : blockEpoch m a < 2^64 := by
  have h : height m a (index m a) < 2^64 := SeenSize.u64At_lt ..
  rw [blockEpoch,ComputeEpochAtSlot.ref_eq_shift _ _ h]
  exact Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) h

theorem postError {m : Memory} {a : Args} {s : Nat} (he : Entry m a)
    (h : ref m a = (s,none)) : Post m a s m := by
  exact ⟨⟨by rw [h],by simp [h],fun _ _ _ => rfl,agrees he⟩,fun _ _ => rfl⟩

theorem postHit {m f : Memory} {a : Args} {i : Nat} (he : Entry m a)
    (h : ref m a = (0,some (matchesRoot m a i))) (w : Write m a.out (matchesRoot m a i) f) :
    Post m a 0 f := by
  refine ⟨⟨by rw [h],?_,fun bad => (bad rfl).elim,agrees he⟩,w.frame⟩
  intro v hv
  rw [h] at hv
  cases Option.some.inj hv
  exact ⟨flagBound ..,w.holds⟩

end Lantern.Reference.ViableLeaf
