import LanternReference.MerkleZeros
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.MerkleZeros

open Lantern.Models Lantern.Contract
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable {m b f : Memory} {a : Args} {i j k p n : Nat}

def value (m : Memory) (a : Args) (i : Nat) := u64At m (a.table+8*i)

theorem value_lt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 :=
  u64At_lt ..

def Inside (a : Args) (p n : Nat) := a.table ≤ p ∧ p+n ≤ a.table+1280
def Mutable (a : Args) (p n : Nat) := a.out ≤ p ∧ p+n ≤ a.out+1280

theorem Inside.fits (h : Inside a p n) (he : Entry m a) : Fits p n := by
  have := he.tableFit
  unfold Inside at h
  unfold Fits at *
  omega

theorem Inside.rd (h : Inside a p n) (q : Address) (hq : Within p n q) : Readable a q := by
  unfold Inside at h
  unfold Readable
  unfold Within at *
  omega

theorem Mutable.fits (h : Mutable a p n) (he : Entry m a) : Fits p n := by
  have := he.outFit
  unfold Fits at *
  unfold Mutable at h
  omega

theorem Mutable.wr (h : Mutable a p n) (q : Address) (hq : Within p n q) : Writable a q := by
  unfold Mutable at h
  unfold Writable
  unfold Within at *
  omega

theorem Inside.atByte (h : Inside a p n) (he : Entry m a) (hi : i < n) :
    Readable a (addr p + addr i) := by
  apply h.rd
  have := h.fits he
  unfold Fits at this
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Mutable.atByte (h : Mutable a p n) (he : Entry m a) (hi : i < n) :
    Writable a (addr p + addr i) := by
  apply h.wr
  have := h.fits he
  unfold Fits at this
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem srcInside (a : Args) (hi : i < 160) : Inside a (a.table+8*i) 8 := by
  unfold Inside
  omega

theorem outInside (a : Args) (hi : i < 160) : Mutable a (a.out+8*i) 8 := by
  unfold Mutable
  omega

structure Prefix (m : Memory) (a : Args) (i : Nat) (b : Memory) : Prop where
  written : ∀ j < i, u64At b (a.out+8*j) = value m a j
  frame : ∀ q, ¬Writable a q → b q = m q

theorem start (m : Memory) (a : Args) : Prefix m a 0 m :=
  ⟨fun _ h => False.elim (by omega),fun _ _ => rfl⟩

theorem Prefix.input (h : Prefix m a i b) (he : Entry m a) (inside : Inside a p 8) :
    u64At b p = u64At m p := by
  have f := inside.fits he
  have := he.apart
  unfold Inside at inside
  unfold Apart at *
  unfold Fits at f
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.frame
  unfold Writable Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Prefix.next (h : Prefix m a i b) (he : Entry m a) (hi : i < 160)
    (w : Write b (a.out+8*i) (value m a i) f) : Prefix m a (i+1) f := by
  constructor
  · intro j hj
    by_cases eq : j = i
    · subst j;exact w.holds.2
    refine Eq.trans ?_ (h.written j (by omega))
    apply GetMaxPayloadGasLimit.u64At_congr
    intro x hx
    apply w.frame
    have := he.outFit
    unfold Fits at this
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · intro q hq
    exact (w.frame q (fun r => hq ((outInside a hi).wr q r))).trans (h.frame q hq)

theorem Prefix.finish (h : Prefix m a 160 f) (he : Entry m a) : Post m a 0 f := by
  refine ⟨⟨rfl,?_⟩,h.frame⟩
  intro j hj
  have hw := h.written (j/8) (by omega)
  unfold value at hw
  have b := congrArg UInt8.ofBitVec (AppendPendingDeposit.eqBytes hw (j%8) (by omega))
  change byteAt f (a.out+8*(j/8)+j%8) = byteAt m (a.table+8*(j/8)+j%8) at b
  rw [show a.out+8*(j/8)+j%8 = a.out+j by omega,
      show a.table+8*(j/8)+j%8 = a.table+j by omega] at b
  exact b.trans (he.constants j hj)

/-- An initialized source for the concrete machine witnesses. -/
def constantMemory (base : Nat) (q : Address) : BitVec 8 :=
  (rootByte (q.toNat-base)).toBitVec

theorem witness {base : Nat} (fit : Fits base 1280)
    (ok : ∀ q, Within base 1280 q → m q = constantMemory base q) :
    ZeroRoots m base := by
  intro j hj
  unfold Fits at fit
  have addrEq : (addr (base+j)).toNat = base+j := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold byteAt
  rw [ok _ (by unfold Within;rw [addrEq];omega)]
  simp [constantMemory,addrEq]

end Lantern.Reference.MerkleZeros
