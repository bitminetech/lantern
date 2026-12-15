import LanternReference.NodeProtocol
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.NodeProtocol

open Lantern.Reference Lantern.Reference.NodeProtocol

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

def validMask (i : Address) := (((21-i) ||| i) >>> 63) - 1
def selected (i : Address) := i &&& validMask i
def early (i : Address) := i + 1 - ((0-i) >>> 63) - ((3-i) >>> 63) - ((5-i) >>> 63)
def methodWord (i : Address) :=
  let j := selected i
  (early j - ((8-j) >>> 63) - ((9-j) >>> 63)) &&& validMask i
def versionWord (i : Address) :=
  let bits := (577#64 <<< 12) + 127 + 127 + 6
  (((bits >>> ((selected i <<< 1).toNat % 64)) &&& 3) + 1) &&& validMask i

private theorem invalid {i : Nat} (h : 22 ≤ i) (hi : i < 2^64) : validMask (addr i) = 0 := by
  unfold validMask
  rw [BitVec.ushiftRight_or_distrib]
  have eq (n : Nat) (hn : n < 2^64) : addr n >>> 63 = addr (n / 2^63) := by
    rw [←BitVec.toNat_inj, BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  rw [eq i hi, show (21 : Address) - addr i = addr (2^64+21-i) by
    rw [←BitVec.toNat_inj,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      show (21 : Address).toNat = 21 from rfl];omega,eq _ (by omega)]
  have cases : ((2^64+21-i)/2^63 = 1 ∧ i/2^63 = 0) ∨
      ((2^64+21-i)/2^63 = 1 ∧ i/2^63 = 1) ∨
      ((2^64+21-i)/2^63 = 0 ∧ i/2^63 = 1) := by omega
  rcases cases with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ <;> rw [u,v] <;> rfl

set_option maxHeartbeats 1500000 in
theorem decode (i : Nat) (hi : i < 2^64) :
    methodWord (addr i) = addr (lookup i).1 ∧ versionWord (addr i) = addr (lookup i).2 ∧
    (lookup i).1 < 2^64 ∧ (lookup i).2 < 2^64 := by
  by_cases h : 22 ≤ i
  · rw [absent h]
    simp [methodWord,versionWord,invalid h hi,addr]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem bounds (_he : Entry m a) : resultWord m a < 2^64 ∧ resultSize m a < 2^64 :=
  (decode (key m a) (DbSize.u64At_lt _ _)).2.2

end Lantern.Proofs.NodeProtocol
