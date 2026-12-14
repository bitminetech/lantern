import LanternReference.SeenFloors
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.SeenFloors

open Lantern.Reference Lantern.Reference.SeenFloors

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

theorem publishAll {left mid right mem : Memory} (he : Entry m a)
    (fr : Framed m a left) (x : Store left mid a.out (firstEpoch m a))
    (y : Store mid right (a.out+8) (firstSync m a))
    (z : Store right mem (a.out+16) (finalized m a)) :
    result m a 0 mem ∧ Framed m a mem := by
  have f := out0 he
  have g := outFit he (d := 8) (by decide)
  refine ⟨⟨rfl,z.keeps f (by unfold Apart;omega) (y.keeps f (by unfold Apart;omega) x.value),
    z.keeps g (by unfold Apart;omega) y.value,z.value⟩,?_⟩
  exact z.frame (by decide) (y.frame (by decide) (x.frame (d := 0) (by decide) fr))

end Lantern.Proofs.SeenFloors
