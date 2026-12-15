import LanternReference.ValidatorRoom
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.ValidatorRoom

open Lantern.Reference Lantern.Reference.ValidatorRoom

variable {m m' m'' : Memory} {a : Args}

structure Store (before after : Memory) (p v : Nat) : Prop where
  value : HoldsU64 after p v
  outside : ∀ q, ¬Within p 8 q → after q = before q

theorem outFit (he : Entry m a) {d : Nat} (h : d+8 ≤ 8) : Fits (a.out+d) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem inOut {d : Nat} (h : d+8 ≤ 8) (q : Address) (hw : Within (a.out+d) 8 q) :
    writable m a q := by
  unfold writable Within at *
  omega

theorem inWord (he : Entry m a) {d j : Nat} (h : d+8 ≤ 8) (hj : j < 8) :
    writable m a (addr (a.out+d)+addr j) :=
  RlpHeader.inside he.outFits h hj

theorem out0 (he : Entry m a) : Fits a.out 8 := outFit he (d := 0) (by decide)

def Framed (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬writable m a q → mem q = m q

theorem Store.frame {d v : Nat} (h : Store m' m'' (a.out+d) v) (le : d+8 ≤ 8)
    (fr : Framed m a m') : Framed m a m'' :=
  fun q hq => (h.outside q (fun w => hq (inOut le q w))).trans (fr q hq)


theorem publishAll {left mem : Memory} (_he : Entry m a)
    (fr : Framed m a left) (x : Store left mem a.out (ref m a)) :
    result m a 0 mem ∧ Framed m a mem :=
  ⟨⟨rfl,x.value⟩,x.frame (d := 0) (by decide) fr⟩

def choose (x y : Address) : Address :=
  x - ((x-y) &&& ((((y ||| (x-y)) >>> 63) - 1)))

theorem choose_eq (x y : Address) (hx : x.toNat < 2^63) :
    (choose x y).toNat = min x.toNat y.toNat := by
  have hy := y.isLt
  have sub := BitVec.toNat_sub x y
  have H (u : Address) : u >>> 63 = if u.toNat < 2^63 then 0#64 else 1#64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := u.isLt
    split <;> simp only [BitVec.toNat_ofNat] <;> omega
  unfold choose
  rw [BitVec.ushiftRight_or_distrib,H,H]
  have mask (v : Address) : v &&& ((0#64 ||| 0#64) - 1) = v := by
    change v &&& BitVec.allOnes 64 = v
    exact BitVec.and_allOnes ..
  split <;> split <;> simp only [mask,show (0#64 ||| 1#64) - 1 = 0#64 by decide,
    show (1#64 ||| 0#64) - 1 = 0#64 by decide, show (1#64 ||| 1#64) - 1 = 0#64 by decide,
    BitVec.and_zero,BitVec.sub_zero,BitVec.toNat_sub] <;> omega

def space (m : Memory) (a : Args) (d k : Nat) :=
  ((addr (field m a (d+16)) - addr (field m a d)) >>> k) - addr (field m a (d+8))

theorem fieldLt (m : Memory) (a : Args) (d : Nat) : field m a d < 2^64 := by
  rw [field, SeenSize.ethRead_eq]
  exact SeenSize.u64At_lt ..

theorem space_eq {d k : Nat} (h : sane m a d (2^k)) :
    (space m a d k).toNat = free m a d (2^k) := by
  have h₁ := fieldLt m a d
  have h₂ := fieldLt m a (d+16)
  have h₃ := fieldLt m a (d+8)
  have a₀ := h.1
  have a₁ := h.2
  have size : extent m a d / 2^k < 2^64 := Nat.lt_of_le_of_lt
    (Nat.div_le_self ..) (Nat.lt_of_le_of_lt (Nat.sub_le ..) h₂)
  rw [space,BitVec.toNat_sub,BitVec.toNat_ushiftRight,BitVec.toNat_sub,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  rw [show (2^64 - field m a d % 2^64 + field m a (d+16) % 2^64) % 2^64 =
      extent m a d by unfold extent; omega]
  unfold free
  omega

def test1 (m : Memory) (a : Args) := space m a 0 7
def test2 (m : Memory) (a : Args) := choose (test1 m a) (space m a 24 3)
def test3 (m : Memory) (a : Args) := choose (test2 m a) (space m a 48 0)
def test4 (m : Memory) (a : Args) := choose (test3 m a) (space m a 72 0)
def test5 (m : Memory) (a : Args) := choose (test4 m a) (space m a 96 3)

theorem answer (he : Entry m a) : (test5 m a).toNat = ref m a := by
  have base : (test1 m a).toNat < 2^57 := by
    rw [test1,space_eq he.validators]
    have := fieldLt m a (0+16)
    simp only [free,extent,Nat.reducePow]
    omega
  have h₂ : (test2 m a).toNat < 2^57 := by rw [test2, choose_eq _ _ (by omega)]; omega
  have h₃ : (test3 m a).toNat < 2^57 := by rw [test3, choose_eq _ _ (by omega)]; omega
  have h₄ : (test4 m a).toNat < 2^57 := by rw [test4, choose_eq _ _ (by omega)]; omega
  rw [test5, choose_eq _ _ (by omega),test4, choose_eq _ _ (by omega),test3, choose_eq _ _ (by omega),
    test2, choose_eq _ _ (by omega),test1,space_eq he.validators,space_eq he.balances,
    space_eq he.previous,space_eq he.current,space_eq he.inactivity]
  rfl

theorem bounds (he : Entry m a) : ref m a < 2^64 := by
  rw [← answer he]
  exact (test5 m a).isLt

end Lantern.Proofs.ValidatorRoom
