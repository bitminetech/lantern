import LanternProofs.GetUnslashedParticipatingIndices

namespace Lantern.Proofs.GetUnslashedParticipatingIndices

open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Reference.ForkDataRoot (Wrote)
open GetIndexForNewBuilder (u64At_lt)
open Lantern.Models
set_option maxHeartbeats 800000
set_option maxRecDepth 24000

variable {m b c d : Memory} {a : Args} {p i j k n : Nat} {xs : List UInt64}

structure Filled (a : Args) (b c : Memory) (j : Nat) (xs : List UInt64) : Prop where
  count : HoldsU64 c (a.out+16) (j+xs.length)
  rows : ∀ l (hl : l < xs.length), HoldsU64 c (dest a (j+l)+24) xs[l].toNat
  same : ∀ q, ¬ Within (a.out+16) 8 q → ¬ Within (dest a j+24) (xs.length*8) q → c q = b q

theorem Filled.endList (h : Wrote b c (a.out+16) 8 j) : Filled a b c j [] := by
  exact ⟨⟨h.value ▸ u64At_lt c _,h.value⟩,by simp,fun q hq _ => h.frame q hq⟩

theorem Filled.keep (h : Filled a b c j xs) (fit : Fits p 8)
    (away : p+8 ≤ a.out+16 ∨ a.out+24 ≤ p) (before : p+8 ≤ dest a j+24) :
    u64At c p = u64At b p := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte fit hl
  apply h.same <;> unfold Within at * <;> omega

theorem Filled.cons (he : Entry m a) (room : extent a ≤ a.room) (lt : j < a.validators)
    (small : i < a.validators) (wr : Wrote b c (dest a j+24) 8 i) (h : Filled a c d (j+1) xs) :
    Filled a b d j (UInt64.ofNat i :: xs) := by
  constructor
  · rw [List.length_cons,show j+(xs.length+1) = j+1+xs.length by omega]
    exact h.count
  · intro l hl
    cases l with
    | zero =>
      rw [Nat.add_zero,List.getElem_cons_zero,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans small he.validatorsLt)]
      exact ⟨Nat.lt_trans small he.validatorsLt,
        (h.keep (destSpan he room lt).fit (by unfold dest;omega) (by unfold dest;omega)).trans wr.value⟩
    | succ l =>
      rw [List.getElem_cons_succ,show j+l.succ = j+1+l by omega]
      exact h.rows l (by simp at hl;omega)
  · intro q x y
    simp only [List.length_cons,dest,Within] at y
    exact (h.same q x (by unfold dest Within;omega)).trans (wr.frame q (by unfold dest Within;omega))

theorem filled (he : Entry m a) (room : extent a ≤ a.room) (wr : Wrote m b (a.out+8) 8 24)
    (h : Filled a b c 0 xs) : Published m a c xs := by
  constructor
  · exact ⟨by decide,(h.keep (outSpan he room (Or.inl rfl)).fit (by omega) (by unfold dest;omega)).trans wr.value⟩
  · simpa using h.count
  · simpa using h.rows
  · intro q nq
    unfold Within at nq
    exact (h.same q (by unfold Within;omega) (by unfold dest Within;omega)).trans
      (wr.frame q (by unfold Within;omega))

theorem Filled.frame (room : extent a ≤ a.room) (h : Filled a b c j xs)
    (small : j+xs.length ≤ a.validators) (fb : Frame m a b) : Frame m a c := by
  intro q hq
  unfold Writable Within at hq
  unfold extent at room
  exact (h.same q (by unfold Within;omega) (by unfold dest Within;omega)).trans (fb q hq)

theorem currentLt (he : Entry m a) : current a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) he.slotLt

theorem clockShift (he : Entry m a) :
    addr a.slot >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset = addr (current a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,AddBuilderToRegistry.addrVal he.slotLt,
    AddBuilderToRegistry.addrVal (currentLt he),Nat.shiftRight_eq_div_pow]
  unfold current
  rw [GetIndexForNewBuilder.slotsPerEpoch_eq_pow]

theorem sourceNext (a : Args) (i : Nat) : addr (source a i)+128 = addr (source a (i+1)) := by
  unfold source
  rw [Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
  exact (BitVec.ofNat_add _ _).symm

theorem flagNext (a : Args) (i : Nat) : addr (atFlag a i)+1 = addr (atFlag a (i+1)) := by
  unfold atFlag
  rw [← Nat.add_assoc]
  exact (BitVec.ofNat_add _ _).symm

theorem leftShift (n i : Nat) : addr n <<< i = addr (n*2^i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]

theorem byteEq (m : Memory) (p : Nat) : readLE m p 1 = u8At m p := by
  simp [readLE,u8At]

theorem byteLt (m : Memory) (p : Nat) : u8At m p < 2^64 := by
  have h : u8At m p < 256 := (byteAt m p).toBitVec.isLt
  omega

end Lantern.Proofs.GetUnslashedParticipatingIndices
