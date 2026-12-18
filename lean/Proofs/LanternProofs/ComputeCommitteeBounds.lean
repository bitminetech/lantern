import LanternProofs.ComputeCommitteeChild

namespace Lantern.Reference.ComputeCommittee
open GetRandaoMix (u64At_lt)
variable {m : Memory} {a : Args} {i k n : Nat}

def next (m : Memory) (a : Args) := u64At m a.index + 1
def product (m : Memory) (a : Args) := len m a * next m a
abbrev Good (m : Memory) (a : Args) :=
  u64At m a.count ≠ 0 ∧ next m a < 2^64 ∧ product m a < 2^64

theorem nextZero (m : Memory) (a : Args) : addr (next m a) = 0 ↔ ¬next m a < 2^64 := by
  have := u64At_lt m a.index
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat]
  unfold next
  change _ = 0 ↔ _
  omega

theorem addrZero (h : i < 2^64) : addr i = 0 ↔ i = 0 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h];rfl

theorem bound (h : Good m a) : start m a < 2^64 ∧ stop m a < 2^64 := by
  have endFit : stop m a < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h.2.2
  exact ⟨Nat.lt_of_le_of_lt (order m a) endFit,endFit⟩

theorem products (m : Memory) (a : Args) : product m a = len m a * u64At m a.index + len m a :=
  Nat.mul_succ _ _

theorem firstFit (h : Good m a) : len m a * u64At m a.index < 2^64 := by
  have := h.2.2
  rw [products] at this
  omega

theorem quotientEq (hi : i < 2^64) (hn : n < 2^64) :
    addr i / addr n = addr (i/n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self i n) hi)]

theorem addrEq (hi : i < 2^64) (hn : n < 2^64) :
    addr i = addr n ↔ i = n := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hn]

theorem difference (m : Memory) (a : Args) :
    addr (product m a) - addr (len m a) = addr (len m a * u64At m a.index) := by
  unfold addr;rw [products,BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem widthEq (m : Memory) (a : Args) :
    addr (stop m a) - addr (start m a) = addr (width m a) := by
  have e : stop m a = width m a + start m a := (Nat.sub_add_cancel (order m a)).symm
  unfold addr;rw [e,BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem requiredFits (he : Entry m a) (v : Valid m a) : 24+8*width m a < 2^64 := by
  have := widthLe v
  have := he.inputLimit
  omega

theorem noCount (h : u64At m a.count = 0) : Failure m a Status.INVALID_SHUFFLED_INDEX := by
  exact .inl ⟨fun v => v.1 h,by rw [ite_eq_left h]⟩

theorem overflow (hc : u64At m a.count ≠ 0) (bad : ¬Products m a) :
    Failure m a Status.INVALID_OVERFLOW := by
  exact .inl ⟨fun v => bad v.2.1,by rw [ite_eq_right hc,ite_eq_right bad]⟩

theorem outOfRange (h : Good m a) (ne : start m a ≠ stop m a) (gt : len m a < stop m a) :
    Failure m a Status.INVALID_SHUFFLED_INDEX := by
  have := order m a
  exact .inl ⟨fun v => v.2.2 ⟨by omega,gt⟩,by rw [ite_eq_right h.1,ite_eq_left (show Products m a from h.2)]⟩

theorem validRange (h : Good m a) (ok : start m a = stop m a ∨ stop m a ≤ len m a) :
    Valid m a := ⟨h.1,h.2,by omega⟩

theorem curLt (h : Good m a) (hi : i ≤ width m a) : start m a + i < 2^64 := by
  have := bound h
  unfold width at hi
  omega

theorem curDone (hi : i ≤ width m a) : stop m a ≤ start m a + i ↔ i = width m a := by
  unfold width at *
  omega

end Lantern.Reference.ComputeCommittee
