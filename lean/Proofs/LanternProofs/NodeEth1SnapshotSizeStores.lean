import LanternReference.NodeEth1SnapshotSize
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.NodeEth1SnapshotSize

open Lantern.Reference Lantern.Reference.NodeEth1SnapshotSize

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


theorem outFit (he : Entry m a) {d : Nat} (h : d+8 ≤ 40) : Fits (a.out+d) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem inOut {d : Nat} (h : d+8 ≤ 40) (q : Address) (hw : Within (a.out+d) 8 q) :
    writable m a q := by
  unfold writable Within at *
  omega

theorem inWord (he : Entry m a) {d j : Nat} (h : d+8 ≤ 40) (hj : j < 8) :
    writable m a (addr (a.out+d)+addr j) :=
  inside he.outFits h hj

theorem out0 (he : Entry m a) : Fits a.out 8 := outFit he (d := 0) (by decide)

def Framed (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬writable m a q → mem q = m q

theorem Store.frame {d v : Nat} (h : Store m' m'' (a.out+d) v) (le : d+8 ≤ 40)
    (fr : Framed m a m') : Framed m a m'' :=
  fun q hq => (h.outside q (fun w => hq (inOut le q w))).trans (fr q hq)


theorem publishAll {m0 m1 m2 m3 m4 m5 : Memory} (he : Entry m a)
    (fr : Framed m a m0) (x0 : Store m0 m1 a.out (length m a))
    (x1 : Store m1 m2 (a.out+8) (blocks m a)) (x2 : Store m2 m3 (a.out+16) (deposits m a))
    (x3 : Store m3 m4 (a.out+24) (leaves m a)) (x4 : Store m4 m5 (a.out+32) (first m a)) :
    result m a 0 m5 ∧ Framed m a m5 := by
  refine ⟨⟨rfl,?_,?_,?_,?_,x4.value⟩,?_⟩
  · have fit := outFit he (d := 0) (by decide)
    apply x4.keeps fit (by unfold Apart;omega)
    apply x3.keeps fit (by unfold Apart;omega)
    apply x2.keeps fit (by unfold Apart;omega)
    apply x1.keeps fit (by unfold Apart;omega)
    exact x0.value
  · have fit := outFit he (d := 8) (by decide)
    apply x4.keeps fit (by unfold Apart;omega)
    apply x3.keeps fit (by unfold Apart;omega)
    apply x2.keeps fit (by unfold Apart;omega)
    exact x1.value
  · have fit := outFit he (d := 16) (by decide)
    apply x4.keeps fit (by unfold Apart;omega)
    apply x3.keeps fit (by unfold Apart;omega)
    exact x2.value
  · have fit := outFit he (d := 24) (by decide)
    apply x4.keeps fit (by unfold Apart;omega)
    exact x3.value

  · have f := x0.frame (d := 0) (by decide) fr
    exact x4.frame (by decide) (x3.frame (by decide) (x2.frame (by decide) (x1.frame (by decide) f)))

end Lantern.Proofs.NodeEth1SnapshotSize
