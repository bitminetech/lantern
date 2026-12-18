import LanternReference.NodeBodyItem
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.NodeBodyItem

open Lantern.Reference Lantern.Reference.NodeBodyItem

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
  inside he.outFits h hj

theorem out0 (he : Entry m a) : Fits a.out 8 := outFit he (d := 0) (by decide)

def Framed (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬writable m a q → mem q = m q

theorem Store.frame {d v : Nat} (h : Store m' m'' (a.out+d) v) (le : d+8 ≤ 24)
    (fr : Framed m a m') : Framed m a m'' :=
  fun q hq => (h.outside q (fun w => hq (inOut le q w))).trans (fr q hq)


theorem publishAll {m0 m1 m2 m3 : Memory} (he : Entry m a) (v : Valid m a)
    (fr : Framed m a m0) (x0 : Store m0 m1 a.out (total m a))
    (x1 : Store m1 m2 (a.out+8) (position m a)) (x2 : Store m2 m3 (a.out+16) (length m a)) :
    result m a 0 m3 ∧ Framed m a m3 := by
  refine ⟨Or.inr ⟨rfl,total m a,position m a,length m a,by rw [ref,ite_eq_left v],?_,?_,x2.value⟩,?_⟩
  · apply x2.keeps (out0 he) (by unfold Apart;omega)
    exact x1.keeps (out0 he) (by unfold Apart;omega) x0.value
  · exact x2.keeps (outFit he (by decide)) (by unfold Apart;omega) x1.value
  · exact x2.frame (by decide) (x1.frame (by decide) (x0.frame (d := 0) (by decide) fr))

theorem directoryOK (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a)
    (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4) : Directory m a := by
  refine ⟨h8,h9,Nat.pos_of_ne_zero h10,?_⟩
  simp only [entries,width] at h11 ⊢
  omega

theorem bodyLt (m : Memory) (a : Args) : bodyLen m a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.sub_le ..) (restLt ..)

theorem extentLt (m : Memory) (a : Args) : extent m a < 2^64 := by
  have h : limit m a < 2^32 := offsetLt ..
  unfold extent
  omega

theorem highLt (m : Memory) (a : Args) : hi m a < 2^64 := by
  unfold hi
  split
  · exact Nat.lt_trans (offsetLt ..) (by decide)
  · exact extentLt ..

theorem indexLt (m : Memory) (a : Args) : index m a < 2^64 := DbSize.u64At_lt ..

theorem byteCountLt (m : Memory) (a : Args) : entries m a * 4 < 2^64 := by
  have := entriesLt m a
  omega

theorem addrPlus (x y : Nat) : addr x + addr y = addr (x+y) := (BitVec.ofNat_add ..).symm

theorem quarter (m : Memory) (a : Args) : addr (table m a) >>> (2 : Nat) = addr (entries m a) := by
  have t := tableLt m a
  have e := entriesLt m a
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
  rfl

theorem reject0 (h : ¬(184 ≤ count m a)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject1 (h : ¬(message m a ≤ count m a)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject2 (h : ¬(88 ≤ rest m a)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject3 (h : ¬(inner m a ≤ rest m a)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject4 (h : ¬(216 ≤ bodyLen m a)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject5 (h : ¬(first m a ≤ limit m a)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject6 (h : ¬(limit m a ≤ bodyLen m a)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject8 (emp : extent m a ≠ 0) (h : ¬(4 ≤ extent m a)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject9 (emp : extent m a ≠ 0) (h : ¬(table m a ≤ extent m a)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject10 (emp : extent m a ≠ 0) (h : ¬(entries m a ≠ 0)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject11 (emp : extent m a ≠ 0) (h : ¬(table m a ≤ entries m a * 4)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject14 (emp : extent m a ≠ 0) (found : index m a < entries m a) (h : ¬(lo m a ≤ hi m a)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

theorem reject15 (emp : extent m a ≠ 0) (found : index m a < entries m a) (h : ¬(hi m a ≤ extent m a)) : ¬Valid m a := by
  simp only [Valid,Header,Directory,Slice,width]
  omega

end Lantern.Proofs.NodeBodyItem
