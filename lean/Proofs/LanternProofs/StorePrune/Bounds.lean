import LanternReference.StorePrune.Projection
import LanternReference.GetCurrentStoreEpoch
import LanternProofs.GetCommitteeCountPerSlot.Draft

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
theorem stride_bounds (pr : Preset) :
    328 ≤ stride pr ∧ stride pr ≤ 576 ∧ stride pr % 8 = 0 := by cases pr <;> decide

theorem row_le (a : Args) (h : i ≤ j) : row a i ≤ row a j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem row_next (a : Args) (i : Nat) :
    row a (i+1) = row a i + stride a.preset := by unfold row;rw [Nat.succ_mul,Nat.add_assoc]

theorem separated (a : Args) (h : i < j) : row a i + stride a.preset ≤ row a j :=
  by rw [← row_next];exact row_le a h

theorem row_aligned (h : Entry m a) (i : Nat) : row a i % 8 = 0 := by
  have al := h.storeAligned
  have mul := (stride_bounds a.preset).2.2
  unfold row base
  rw [show fixed = 2224 by rfl,Nat.add_mod,Nat.mul_mod,mul,Nat.mul_zero]
  omega

theorem extent (h : Entry m a) :
    a.store + 2224 ≤ row a a.blocks ∧ row a a.blocks ≤ a.store + a.valOffset ∧
    a.store + a.valOffset + a.validators*32 ≤ a.store + a.extent ∧
    a.store + a.extent ≤ 2^64 := by
  refine ⟨?_,h.blocksFit,h.votersFit,h.storeFit⟩
  unfold row base;exact Nat.le_add_right _ _

theorem counts (h : Entry m a) :
    a.blocks < missing ∧ required a < 2^64 ∧ a.validators < 2^64 ∧ a.room < 2^64 := by
  have sz := extent h
  have bound : a.blocks * 328 ≤ a.blocks * stride a.preset :=
    Nat.mul_le_mul_left _ (stride_bounds _).1
  have cap := h.capacity ▸ u64At_lt m a.scratch
  unfold row base at sz
  unfold missing Ancestor.missing required
  omega

theorem tableBounds (h : Entry m a) (ok : required a ≤ a.room) :
    a.scratch + 1048600 ≤ table a ∧ table a + 8*a.blocks ≤ a.scratch+a.room ∧
    a.scratch+a.room ≤ 2^64 ∧ table a % 8 = 0 ∧ table a = a.scratch + (boundary a - 8*a.blocks) := by
  have al := h.scratchAligned
  have sz := h.scratchFit
  unfold Fits at sz
  unfold required at ok
  unfold table boundary;omega

theorem rowBounds (h : Entry m a) (hi : i < a.blocks) :
    base a ≤ row a i ∧ row a i + stride a.preset ≤ row a a.blocks ∧
    Fits (row a i) (stride a.preset) := by
  have sz := extent h
  have last := separated a hi
  exact ⟨Nat.le_add_right ..,last,by unfold Fits;omega⟩

theorem rowWord (h : Entry m a) (hi : i < a.blocks)
    (hoff : p+8 ≤ stride a.preset) (hp : p%8 = 0) :
    Fits (row a i+p) 8 ∧ (row a i+p)%8 = 0 ∧
    ∀ q, Within (row a i+p) 8 q → Within a.store a.extent q := by
  have sz := extent h
  have bound := rowBounds h hi
  have al := row_aligned h i
  unfold base at bound
  refine ⟨by unfold Fits;omega,by omega,?_⟩
  intro q hq
  unfold Within at *
  omega

theorem tableWord (h : Entry m a) (ok : required a ≤ a.room) (hi : i < a.blocks) :
    Fits (cell a i) 8 ∧ cell a i%8 = 0 ∧
    ∀ q, Within (cell a i) 8 q → Within (table a) (8*a.blocks) q := by
  have bd := tableBounds h ok
  unfold cell
  refine ⟨by unfold Fits;omega,by omega,?_⟩
  intro q hq; unfold Within at *;omega

theorem tableApart (h : Entry m a) (ok : required a ≤ a.room) :
    Apart a.store a.extent (table a) (8*a.blocks) := by
  have bd := tableBounds h ok
  have ap := h.apart
  unfold Apart at *;omega

theorem wordEq (fit : Fits p 8)
    (h : ∀ q, Within p 8 q → b q = m q) : u64At b p = u64At m p := by
  apply sameRead
  intro i hi
  apply h
  have eq : (addr (p+i)).toNat = p+i := Nat.mod_eq_of_lt (by unfold Fits at fit;omega)
  unfold Within;rw [eq];omega

theorem rank_le (m : Memory) (a : Args) (f i : Nat) : rank m a f i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [rank];split <;> omega

theorem rank_mono (m : Memory) (a : Args) (f : Nat) (h : i ≤ j) :
    rank m a f i ≤ rank m a f j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank];omega

theorem rank_lt (hi : i < j) (live : keep m a f i) :
    rank m a f i < rank m a f j := by
  have h := rank_mono m a f (i := i+1) hi
  rw [rank,ite_eq_left live] at h;omega

theorem rank_start (h : Entry m a) (hf : f < a.blocks) {j : Nat} (hj : j ≤ f) :
    rank m a f j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [rank,earlier h (by omega) (by omega),ih (by omega)]
    rfl

theorem remap_live (h : Entry m a) (hi : i < a.blocks) :
    remap m a f i ≠ missing ↔ keep m a f i = true := by
  have sz := (counts h).1
  have lt := rank_le m a f i
  rw [remap,ite_eq_left hi]
  split
  · exact iff_of_true (by omega) (by assumption)
  · simp_all

theorem parentLive (h : Entry m a) (hi : i < a.blocks) (ne : i ≠ f) (live : keep m a f i) :
    f ≤ parent m a i ∧ parent m a i < i ∧ keep m a f (parent m a i) := by
  rw [keep_step h hi,ite_eq_right ne] at live
  split at live
  · contradiction
  have prev := (h.order i hi).resolve_left (by assumption)
  refine ⟨?_,prev,live⟩
  apply Nat.le_of_not_gt
  intro bad
  rw [earlier h (by omega) (by omega)] at live
  contradiction

end Lantern.Reference.StorePrune
