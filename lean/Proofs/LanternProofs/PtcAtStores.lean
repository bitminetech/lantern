import LanternReference.PtcAt
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.PtcAt

open Lantern.Reference Lantern.Reference.PtcAt

variable {m m' m'' : Memory} {a : Args}

structure Store (before after : Memory) (p v : Nat) : Prop where
  value : HoldsU64 after p v
  outside : ∀ q, ¬Within p 8 q → after q = before q

theorem Store.keeps {p v q w : Nat} (h : Store m' m'' p v) (fit : Fits q 8)
    (apart : Apart p 8 q 8) (old : HoldsU64 m' q w) : HoldsU64 m'' q w := by
  refine ⟨old.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) old.2⟩
  intro i hi
  apply h.outside
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


theorem outFit (he : Entry m a) {d : Nat} (h : d+8 ≤ 16) : Fits (a.out+d) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem inOut {d : Nat} (h : d+8 ≤ 16) (q : Address) (hw : Within (a.out+d) 8 q) :
    writable m a q := by
  unfold writable Within at *
  omega

theorem inWord (he : Entry m a) {d j : Nat} (h : d+8 ≤ 16) (hj : j < 8) :
    writable m a (addr (a.out+d)+addr j) :=
  RlpHeader.inside he.outFits h hj

theorem out0 (he : Entry m a) : Fits a.out 8 := outFit he (d := 0) (by decide)

def Framed (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬writable m a q → mem q = m q

theorem Store.frame {d v : Nat} (h : Store m' m'' (a.out+d) v) (le : d+8 ≤ 16)
    (fr : Framed m a m') : Framed m a m'' :=
  fun q hq => (h.outside q (fun w => hq (inOut le q w))).trans (fr q hq)

def resultWord (m : Memory) (a : Args) := (ref m a).1
def resultSize (m : Memory) (a : Args) := (ref m a).2

theorem publishAll {left mid mem : Memory} (he : Entry m a)
    (fr : Framed m a left) (x : Store left mid a.out (resultWord m a))
    (y : Store mid mem (a.out+8) (resultSize m a)) :
    result m a 0 mem ∧ Framed m a mem := by
  refine ⟨⟨rfl,y.keeps (out0 he) (by unfold Apart;omega) x.value,y.value⟩,?_⟩
  · exact y.frame (by decide) (x.frame (d := 0) (by decide) fr)

def amount (lg : Address) := lg.toNat % 64
def raw (c s lg : Address) :=
  s - ((c >>> amount lg) <<< amount lg) + ((1 : Address) <<< amount lg)
def testBits (c s g lg : Address) :=
  let epoch := s >>> amount lg
  let d := epoch + 1 - (c >>> amount lg)
  (epoch - g) ||| g ||| d ||| (2 - d)
def invalid (c s g lg : Address) := testBits c s g lg >>> 63

private theorem high (v : Address) : v >>> 63 = 0#64 ↔ v.toNat < 2^63 := by
  rw [←BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      show (0#64).toNat = 0 from rfl]
  omega

private theorem other (v : Address) (h : v >>> 63 ≠ 0#64) : v >>> 63 = 1 := by
  have hv := v.isLt
  rw [ne_eq,high] at h
  rw [←BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      show (1 : Address).toNat = 1 from rfl]
  omega

private theorem accepts (c s g l : Nat) (hc : c < 2^64) (hs : s < 2^64) (hg : g < 2^64)
    (hl : l = 3 ∨ l = 5) :
    invalid (addr c) (addr s) (addr g) (addr l) = 0#64 ↔
      g ≤ s/2^l ∧ c/2^l ≤ s/2^l+1 ∧ s/2^l ≤ c/2^l+1 := by
  have ha : amount (addr l) = l := by rcases hl with rfl|rfl <;> rfl
  simp only [invalid,testBits,ha,BitVec.ushiftRight_or_distrib,BitVec.or_eq_zero_iff,high,
    BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat,show (1:Address).toNat = 1 from rfl,show (2:Address).toNat = 2 from rfl]
  rcases hl with rfl|rfl <;> omega

private theorem calculation (c s g l : Nat) (hc : c < 2^64) (hs : s < 2^64) (hg : g < 2^64)
    (hl : l = 3 ∨ l = 5) :
    let bad := invalid (addr c) (addr s) (addr g) (addr l)
    let w := window (2^l) c s g
    raw (addr c) (addr s) (addr l) &&& (bad - 1) = addr w.1 ∧
    (0-bad) &&& 71 = addr w.2 ∧ w.1 < 2^64 ∧ w.2 < 2^64 := by
  dsimp only
  unfold window
  have h := accepts c s g l hc hs hg hl
  split
  next good =>
    rw [h.mpr good]
    have ha : amount (addr l) = l := by rcases hl with rfl|rfl <;> rfl
    rw [show (0#64 - 1) = BitVec.allOnes 64 from rfl,BitVec.and_allOnes]
    refine ⟨?_,by change (0#64-0#64) &&& 71 = addr 0;decide,?_,by change 0 < 2^64;decide⟩
    · simp only [raw,ha,←BitVec.toNat_inj,BitVec.toNat_add,BitVec.toNat_sub,
        BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
        BitVec.toNat_ofNat,show (1:Address).toNat = 1 from rfl]
      rcases hl with rfl|rfl <;> omega
    · rcases hl with rfl|rfl <;> omega
  next bad =>
    have one : invalid (addr c) (addr s) (addr g) (addr l) = 1 := other _ (mt h.mp bad)
    rw [one,BitVec.sub_self,BitVec.and_zero]
    exact ⟨rfl,rfl,by decide,by decide⟩

theorem computed (he : Entry m a) :
    let bad := invalid (addr (currentSlot m a)) (addr (requested m a)) (addr (forkEpoch m a)) (addr (shift m a))
    raw (addr (currentSlot m a)) (addr (requested m a)) (addr (shift m a)) &&& (bad-1) =
      addr (resultWord m a) ∧ (0-bad) &&& 71 = addr (resultSize m a) ∧
      resultWord m a < 2^64 ∧ resultSize m a < 2^64 := by
  dsimp only [resultWord,resultSize]
  rw [refEq,ComputeEpochAtSlot.slotsPerEpoch_eq_pow,he.width]
  exact calculation _ _ _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)
    (GetCurrentEpoch.u64At_lt _ _) (by cases a.preset <;> decide)

theorem bounds (he : Entry m a) : resultWord m a < 2^64 ∧ resultSize m a < 2^64 :=
  (computed he).2.2

end Lantern.Proofs.PtcAt
