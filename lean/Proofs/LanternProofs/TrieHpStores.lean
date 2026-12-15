import LanternReference.TrieHp
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.TrieHp

open Lantern.Reference Lantern.Reference.TrieHp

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

def resultWord (m : Memory) (a : Args) := output (value m a) (flag m a) (size m a)
def resultSize (m : Memory) (a : Args) := length (size m a)

theorem publishAll {left mid mem : Memory} (he : Entry m a)
    (fr : Framed m a left) (x : Store left mid a.out (resultWord m a))
    (y : Store mid mem (a.out+8) (resultSize m a)) :
    result m a 0 mem ∧ Framed m a mem := by
  obtain ⟨bytes,eq,pk,n⟩ := packed he
  refine ⟨⟨rfl,bytes,eq,?_,?_⟩,?_⟩
  · rw [pk]
    exact y.keeps (out0 he) (by unfold Apart;omega) x.value
  · rw [n]; exact y.value
  · exact y.frame (by decide) (x.frame (d := 0) (by decide) fr)

private theorem small {n : Nat} (h : n ≤ 10) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega

theorem bounds (he : Entry m a) : resultWord m a < 2^64 ∧ resultSize m a < 2^64 := by
  have all (v f n : Nat) (hn : n ≤ 10) (hv : v < 16^n) (hf : f = 0 ∨ f = 2) :
      output v f n < 2^64 ∧ length n < 2^64 := by
    unfold output length header
    rcases small hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (rcases hf with rfl|rfl <;> simp <;> omega)
  exact all _ _ _ (countBound he) (sliceLt _ _ (countBound he)) he.mode

def field (k f n : Address) :=
  ((k <<< ((f <<< 2).toNat % 64)) >>> 1) >>> ((63#64 - (n <<< 2) : Address).toNat % 64)
def pairs (n : Address) := n >>> 1
def tag (f n : Address) := (f + (n - pairs n - pairs n)) <<< 4
def extra (p : Address) := (0-p) >>> 63
def encodedLength (p : Address) := extra p + (p+1)
def lead (p : Address) := (p+1+127+1) &&& (0-extra p)
def upper (h t p : Address) := ((h <<< 8) + t) <<< ((p <<< 3).toNat % 64)

theorem sizeEq (he : Entry m a) : addr (stop m a) - addr (first m a) = addr (size m a) := by
  have lo := he.ordered
  have hi := he.bounded
  unfold size
  rw [← BitVec.toNat_inj,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem fieldEq (he : Entry m a) :
    field (addr (key m a)) (addr (first m a)) (addr (size m a)) = addr (value m a) := by
  have hn := countBound he
  have hf : first m a ≤ 10 := Nat.le_trans he.ordered he.bounded
  have left : (addr (first m a) <<< 2).toNat % 64 = 4*first m a := by
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
  have right : (63#64 - (addr (size m a) <<< 2) : Address).toNat % 64 = 63-4*size m a := by
    rw [BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
      show (63#64).toNat = 63 from rfl];omega
  have hk : key m a < 2^64 := DbSize.u64At_lt _ _
  have hv : value m a < 2^64 := by
    have h := sliceLt (key m a) (first m a) hn
    have hle : 16^(size m a) ≤ 16^10 := Nat.pow_le_pow_right (by decide) hn
    exact Nat.lt_of_lt_of_le h (Nat.le_trans hle (by decide))
  rw [field,left,right,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hv,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← Nat.pow_add,
    show 1+(63-4*size m a) = 4*(16-size m a) by omega,Nat.pow_mul,Nat.pow_mul]
  rfl

theorem lengthEq (he : Entry m a) :
    encodedLength (pairs (addr (size m a))) = addr (resultSize m a) := by
  have aux (n : Nat) (h : n ≤ 10) : encodedLength (pairs (addr n)) = addr (length n) := by
    rcases small h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact aux _ (countBound he)

theorem wordEq (he : Entry m a) :
    let n := addr (size m a)
    addr (value m a) + upper (lead (pairs n)) (tag (addr (flag m a)) n) (pairs n) =
      addr (resultWord m a) := by
  have aux (v f n : Nat) (hf : f = 0 ∨ f = 2) (h : n ≤ 10) :
      addr v + upper (lead (pairs (addr n))) (tag (addr f) (addr n)) (pairs (addr n)) =
        addr (output v f n) := by
    unfold output addr
    rw [BitVec.ofNat_add,BitVec.add_comm]
    rcases small h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hf with rfl|rfl <;> rfl
  exact aux _ _ _ he.mode (countBound he)

end Lantern.Proofs.TrieHp
