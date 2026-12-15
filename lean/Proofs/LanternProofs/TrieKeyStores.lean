import LanternReference.TrieKey
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.TrieKey

open Lantern.Reference Lantern.Reference.TrieKey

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


theorem outFit (he : Entry m a) {d : Nat} (h : d+8 ≤ 24) : Fits (a.out+d) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem inOut {d : Nat} (h : d+8 ≤ 24) (q : Address) (hw : Within (a.out+d) 8 q) :
    writable m a q := by
  unfold writable Within at *
  omega

theorem inWord (he : Entry m a) {d j : Nat} (h : d+8 ≤ 24) (hj : j < 8) :
    writable m a (addr (a.out+d)+addr j) :=
  RlpHeader.inside he.outFits h hj

theorem out0 (he : Entry m a) : Fits a.out 8 := outFit he (d := 0) (by decide)

def Framed (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬writable m a q → mem q = m q

theorem Store.frame {d v : Nat} (h : Store m' m'' (a.out+d) v) (le : d+8 ≤ 24)
    (fr : Framed m a m') : Framed m a m'' :=
  fun q hq => (h.outside q (fun w => hq (inOut le q w))).trans (fr q hq)

theorem publishAll {left mid right mem : Memory} (he : Entry m a)
    (fr : Framed m a left) (x : Store left mid a.out (key m a))
    (y : Store mid right (a.out+8) (nibbles m a))
    (z : Store right mem (a.out+16) (index m a)) :
    result m a 0 mem ∧ Framed m a mem := by
  have f := out0 he
  have g := outFit he (d := 8) (by decide)
  obtain ⟨bytes,eq,pk,n⟩ := packed he
  refine ⟨⟨rfl,bytes,eq,?_,?_,z.value⟩,?_⟩
  · rw [pk]
    exact z.keeps f (by unfold Apart;omega) (y.keeps f (by unfold Apart;omega) x.value)
  · rw [n]
    exact z.keeps g (by unfold Apart;omega) y.value
  exact z.frame (by decide) (y.frame (by decide) (x.frame (d := 0) (by decide) fr))

set_option linter.unusedSimpArgs false

local macro "word_arithmetic" : tactic =>
  `(tactic| (rw [← BitVec.toNat_inj]
             simp only [show (0:Address).toNat = 0 from rfl, show (1:Address).toNat = 1 from rfl,
               show (3:Address).toNat = 3 from rfl, show (127:Address).toNat = 127 from rfl,
               show (128:Address).toNat = 128 from rfl, addr, BitVec.toNat_ofNat,
               BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_add,
               BitVec.toNat_sub, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
             omega))

def rotate (p n : Address) :=
  let l := (p+1-n) >>> 63
  let h := (n-(p+1)) >>> 63
  (p+l) &&& (0-l-h)

def high (i : Address) := (127-i) >>> 63
def absent (i : Address) (k : Nat) := ((i >>> k)-1) >>> 63
def count (i : Address) := high i + 3 - absent i 8 - absent i 16 - absent i 24
def start (i : Address) := (high i + ((i-1) >>> 63)) <<< 7
def distance (n : Address) := 56 - (n <<< 3)
def encoded (i : Address) :=
  ((start i + count i) <<< 56) ||| (i <<< ((distance (count i)).toNat % 64))

theorem rotated (he : Entry m a) :
    rotate (addr (position m a)) (addr (span m a)) = addr (index m a) := by
  have p := he.bounded
  have n := he.small
  unfold rotate index original
  dsimp only
  split
  · rw [show (addr (position m a)+1-addr (span m a)) >>> 63 = 1 from by word_arithmetic,
        show (addr (span m a)-(addr (position m a)+1)) >>> 63 = 0 from by word_arithmetic]
    rw [show (0:Address)-1-0 = BitVec.allOnes 64 from rfl,BitVec.and_allOnes]
    exact (BitVec.ofNat_add ..).symm
  split
  · rw [show (addr (position m a)+1-addr (span m a)) >>> 63 = 0 from by word_arithmetic,
        show (addr (span m a)-(addr (position m a)+1)) >>> 63 = 0 from by word_arithmetic]
    simp [addr]
  · rw [show (addr (position m a)+1-addr (span m a)) >>> 63 = 0 from by word_arithmetic,
        show (addr (span m a)-(addr (position m a)+1)) >>> 63 = 1 from by word_arithmetic]
    rw [show (0:Address)-0-1 = BitVec.allOnes 64 from rfl,BitVec.and_allOnes]
    exact BitVec.add_zero _

set_option maxHeartbeats 1800000 in
theorem countEq {i : Nat} (bound : i < 2^32) : count (addr i) = addr (width i) := by
  rw [widths bound]
  unfold count high absent
  repeat' split
  all_goals word_arithmetic

theorem nibbleEq (he : Entry m a) :
    let n := count (addr (index m a)) + 1
    n+n = addr (nibbles m a) := by
  rw [countEq (indexBound he)]
  unfold nibbles
  dsimp only
  unfold addr
  rw [Nat.mul_two,BitVec.ofNat_add,BitVec.ofNat_add]
  rfl

private theorem putBytes (x y : Nat) (hx : x < 256) (hy : y < 2^56) :
    (addr x <<< 56) ||| addr y = addr (x*2^56+y) := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show x < 2^64 by omega),
    Nat.mod_eq_of_lt (show x <<< 56 < 2^64 by rw [Nat.shiftLeft_eq];omega),
    Nat.mod_eq_of_lt (show y < 2^64 by omega),Nat.mod_eq_of_lt (show x*2^56+y < 2^64 by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt hy,Nat.shiftLeft_eq]

set_option maxHeartbeats 1100000 in
theorem keyEq {i : Nat} (bound : i < 2^32) : encoded (addr i) = addr (aligned i) := by
  rw [encoded,countEq bound,aligned,widths bound]
  by_cases low : i < 128
  · rw [ite_eq_left low,ite_eq_left low]
    have h : start (addr i) = if i = 0 then 128 else 0 := by
      unfold start high
      split <;> (word_arithmetic)
    rw [h,RlpUint.lowTag]
    split
    · subst i; rfl
    · change (0#64 ||| addr i <<< 56) = _
      rw [BitVec.zero_or]
      word_arithmetic
  rw [ite_eq_right low,ite_eq_right low]
  have h : start (addr i) = 128 := by unfold start high; word_arithmetic
  rw [h]
  have large (k : Nat) (hk : k ≤ 4) (fit : i * 2^(56-8*k) < 2^56) :
      ((128 + addr k) <<< 56) ||| (addr i <<< ((distance (addr k)).toNat % 64)) =
        addr ((128+k)*2^56 + i*2^(56-8*k)) := by
    rw [← putBytes (128+k) _ (by omega) fit]
    unfold addr
    rw [BitVec.ofNat_add]
    have dist : (distance (addr k)).toNat % 64 = 56-8*k := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
    unfold addr at dist
    rw [dist]
    have sh : BitVec.ofNat 64 i <<< (56-8*k) = BitVec.ofNat 64 (i*2^(56-8*k)) := by
      rw [← BitVec.toNat_inj,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.shiftLeft_eq]
    rw [sh]
    rfl
  repeat' split
  all_goals apply large <;> omega

end Lantern.Proofs.TrieKey
