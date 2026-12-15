import LanternReference.ProduceBidParts
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.ProduceBidParts

open Lantern.Reference Lantern.Reference.ProduceBidParts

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


theorem outFit (he : Entry m a) {d : Nat} (h : d+8 ≤ 56) : Fits (a.out+d) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem inOut {d : Nat} (h : d+8 ≤ 56) (q : Address) (hw : Within (a.out+d) 8 q) :
    writable m a q := by
  unfold writable Within at *
  omega

theorem inWord (he : Entry m a) {d j : Nat} (h : d+8 ≤ 56) (hj : j < 8) :
    writable m a (addr (a.out+d)+addr j) :=
  RlpHeader.inside he.outFits h hj

theorem out0 (he : Entry m a) : Fits a.out 8 := outFit he (d := 0) (by decide)

def Framed (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬writable m a q → mem q = m q

theorem Store.frame {d v : Nat} (h : Store m' m'' (a.out+d) v) (le : d+8 ≤ 56)
    (fr : Framed m a m') : Framed m a m'' :=
  fun q hq => (h.outside q (fun w => hq (inOut le q w))).trans (fr q hq)

def word0 (m : Memory) (a : Args) := msg m a
def word1 (m : Memory) (a : Args) := hdr m a + msg m a
def word2 (m : Memory) (a : Args) := blobs m a - hdr m a
def word3 (m : Memory) (a : Args) := blobs m a + msg m a
def word4 (m : Memory) (a : Args) := reqs m a - blobs m a
def word5 (m : Memory) (a : Args) := reqs m a + msg m a
def word6 (m : Memory) (a : Args) := total m a - (reqs m a + msg m a)

theorem bounds (he : Entry m a) :
    word0 m a < 2^64 ∧ word1 m a < 2^64 ∧ word2 m a < 2^64 ∧ word3 m a < 2^64 ∧ word4 m a < 2^64 ∧ word5 m a < 2^64 ∧ word6 m a < 2^64 := by
  obtain ⟨h,c,r⟩ := he.ordered
  have bound : total m a < 2^64 := by
    rw [total,field,SeenSize.ethRead_eq]
    exact SeenSize.u64At_lt ..
  unfold word0 word1 word2 word3 word4 word5 word6
  omega

private theorem gaps (a : Args) (i j : Nat) (lt : i+8 ≤ j) :
    Apart (a.out+j) 8 (a.out+i) 8 := by unfold Apart; omega

theorem offsetSub {x y : Nat} (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  rw [← Nat.sub_add_cancel h,show addr (x-y+y) = addr (x-y) + addr y from BitVec.ofNat_add ..]
  rw [Nat.add_sub_cancel, BitVec.add_sub_cancel]

theorem differences (he : Entry m a) :
    addr (blobs m a) - addr (hdr m a) = addr (word2 m a) ∧
    addr (reqs m a) - addr (blobs m a) = addr (word4 m a) ∧
    addr (total m a) - (addr (reqs m a) + addr (msg m a)) = addr (word6 m a) := by
  obtain ⟨h,c,r⟩ := he.ordered
  refine ⟨offsetSub h,offsetSub c,?_⟩
  rw [← show addr (reqs m a + msg m a) = addr (reqs m a) + addr (msg m a) from BitVec.ofNat_add ..]
  exact offsetSub (by omega : reqs m a + msg m a ≤ total m a)

private theorem preserve {v0 v1 v2 v3 v4 v5 v6 : Nat} {m0 m1 m2 m3 m4 m5 m6 m7 : Memory} (he : Entry m a)
    (fr : Framed m a m0)
    (x0 : Store m0 m1 a.out (v0))
    (x1 : Store m1 m2 (a.out+8) (v1))
    (x2 : Store m2 m3 (a.out+16) (v2))
    (x3 : Store m3 m4 (a.out+24) (v3))
    (x4 : Store m4 m5 (a.out+32) (v4))
    (x5 : Store m5 m6 (a.out+40) (v5))
    (x6 : Store m6 m7 (a.out+48) (v6))
    (verified : ref m a = some ⟨v0,v1,v2,v3,v4,v5,v6⟩) : result m a 0 m7 ∧ Framed m a m7 := by
  refine ⟨⟨rfl,_,verified,?_,?_,?_,?_,?_,?_,x6.value⟩,?_⟩
  · change HoldsU64 m7 (a.out+0) (v0)
    exact x6.keeps (w := v0) (q := a.out+0) (outFit he (d := 0) (by decide)) (gaps a 0 48 (by decide)) (x5.keeps (w := v0) (q := a.out+0) (outFit he (d := 0) (by decide)) (gaps a 0 40 (by decide)) (x4.keeps (w := v0) (q := a.out+0) (outFit he (d := 0) (by decide)) (gaps a 0 32 (by decide)) (x3.keeps (w := v0) (q := a.out+0) (outFit he (d := 0) (by decide)) (gaps a 0 24 (by decide)) (x2.keeps (w := v0) (q := a.out+0) (outFit he (d := 0) (by decide)) (gaps a 0 16 (by decide)) (x1.keeps (w := v0) (q := a.out+0) (outFit he (d := 0) (by decide)) (gaps a 0 8 (by decide)) (x0.value))))))
  · change HoldsU64 m7 (a.out+8) (v1)
    exact x6.keeps (w := v1) (q := a.out+8) (outFit he (d := 8) (by decide)) (gaps a 8 48 (by decide)) (x5.keeps (w := v1) (q := a.out+8) (outFit he (d := 8) (by decide)) (gaps a 8 40 (by decide)) (x4.keeps (w := v1) (q := a.out+8) (outFit he (d := 8) (by decide)) (gaps a 8 32 (by decide)) (x3.keeps (w := v1) (q := a.out+8) (outFit he (d := 8) (by decide)) (gaps a 8 24 (by decide)) (x2.keeps (w := v1) (q := a.out+8) (outFit he (d := 8) (by decide)) (gaps a 8 16 (by decide)) (x1.value)))))
  · change HoldsU64 m7 (a.out+16) (v2)
    exact x6.keeps (w := v2) (q := a.out+16) (outFit he (d := 16) (by decide)) (gaps a 16 48 (by decide)) (x5.keeps (w := v2) (q := a.out+16) (outFit he (d := 16) (by decide)) (gaps a 16 40 (by decide)) (x4.keeps (w := v2) (q := a.out+16) (outFit he (d := 16) (by decide)) (gaps a 16 32 (by decide)) (x3.keeps (w := v2) (q := a.out+16) (outFit he (d := 16) (by decide)) (gaps a 16 24 (by decide)) (x2.value))))
  · change HoldsU64 m7 (a.out+24) (v3)
    exact x6.keeps (w := v3) (q := a.out+24) (outFit he (d := 24) (by decide)) (gaps a 24 48 (by decide)) (x5.keeps (w := v3) (q := a.out+24) (outFit he (d := 24) (by decide)) (gaps a 24 40 (by decide)) (x4.keeps (w := v3) (q := a.out+24) (outFit he (d := 24) (by decide)) (gaps a 24 32 (by decide)) (x3.value)))
  · change HoldsU64 m7 (a.out+32) (v4)
    exact x6.keeps (w := v4) (q := a.out+32) (outFit he (d := 32) (by decide)) (gaps a 32 48 (by decide)) (x5.keeps (w := v4) (q := a.out+32) (outFit he (d := 32) (by decide)) (gaps a 32 40 (by decide)) (x4.value))
  · change HoldsU64 m7 (a.out+40) (v5)
    exact x6.keeps (w := v5) (q := a.out+40) (outFit he (d := 40) (by decide)) (gaps a 40 48 (by decide)) (x5.value)
  · exact x6.frame (d := 48) (by decide) (x5.frame (d := 40) (by decide) (x4.frame (d := 32) (by decide) (x3.frame (d := 24) (by decide) (x2.frame (d := 16) (by decide) (x1.frame (d := 8) (by decide) (x0.frame (d := 0) (by decide) (fr)))))))

theorem publishAll {m0 m1 m2 m3 m4 m5 m6 m7 : Memory} (he : Entry m a)
    (fr : Framed m a m0)
    (x0 : Store m0 m1 a.out (word0 m a))
    (x1 : Store m1 m2 (a.out+8) (word1 m a))
    (x2 : Store m2 m3 (a.out+16) (word2 m a))
    (x3 : Store m3 m4 (a.out+24) (word3 m a))
    (x4 : Store m4 m5 (a.out+32) (word4 m a))
    (x5 : Store m5 m6 (a.out+40) (word5 m a))
    (x6 : Store m6 m7 (a.out+48) (word6 m a))
    : result m a 0 m7 ∧ Framed m a m7 := by
  obtain ⟨h,c,r⟩ := he.ordered
  have verified : ref m a = some ⟨word0 m a,word1 m a,word2 m a,word3 m a,
      word4 m a,word5 m a,word6 m a⟩ := by
    rw [ref,split_eq h c r]
    rfl
  exact preserve he fr x0 x1 x2 x3 x4 x5 x6 verified

end Lantern.Proofs.ProduceBidParts
