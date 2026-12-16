import LanternReference.GetPtc
import LanternReference.Ancestor
import LanternReference.AllZero

namespace Lantern.Reference.GetPtc
open Lantern.Models Lantern.Contract
export Ancestor (Write)
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

variable {m : Memory} {a : Args}

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

theorem postError (h : ¬available m a) : Post m a 71 m := by
  refine ⟨⟨fun _ _ => agrees,?_⟩,fun _ _ => rfl⟩
  rw [refEq,ite_eq_right h]
  exact ⟨rfl,rfl⟩

def rounds (p : Preset) := count p / 4
theorem countEq (p : Preset) : count p = 4 * rounds p := by cases p <;> rfl
theorem roundsBound (p : Preset) : 0 < rounds p ∧ rounds p ≤ 128 := by cases p <;> decide
theorem srcBounds (h : available m a) :
    a.state ≤ source m a ∧ source m a + width a.preset ≤ a.state + extent a.preset := by
  have b := Nat.mul_le_mul_right (width a.preset) (inRange h)
  simp only [Nat.succ_mul] at b
  unfold source row extent
  omega

def src (m : Memory) (a : Args) (k : Nat) := source m a + 8*k
def dst (a : Args) (k : Nat) := a.out + 8*k
def item (m : Memory) (a : Args) (k : Nat) := u64At m (src m a k)

structure Prefix (m : Memory) (a : Args) (k : Nat) (f : Memory) : Prop where
  ok : ∀ i, i < k → HoldsU64 f (dst a i) (item m a i)
  frame : ∀ q, ¬Within a.out (8*k) q → f q = m q

theorem empty (m : Memory) (a : Args) : Prefix m a 0 m := ⟨by simp, fun _ _ => rfl⟩

theorem dstFits (he : Entry m a) {k : Nat} (hk : k < count a.preset) : Fits (dst a k) 8 := by
  have := he.outFits
  unfold Fits dst width at *
  omega

theorem dstWithin {k : Nat} (hk : k < count a.preset) (q : Address)
    (hq : Within (dst a k) 8 q) : Writable a q := by
  unfold Writable width Within dst at *
  omega

theorem srcWithin (h : available m a) {k : Nat} (hk : k < count a.preset) (q : Address)
    (hq : Within (src m a k) 8 q) : Readable a q := by
  have := srcBounds h
  left
  unfold Within src width at *
  omega

theorem Prefix.push {k : Nat} {b f : Memory} (h : Prefix m a k b) (he : Entry m a)
    (hk : k < count a.preset) (w : Write b (dst a k) (item m a k) f) : Prefix m a (k+1) f := by
  constructor
  · intro i hi
    by_cases eq : i = k
    · subst i;exact w.holds
    obtain ⟨bd,rd⟩ := h.ok i (by omega)
    refine ⟨bd,Eq.trans (AllZero.readLE_agree f b (dst a i) 8 ?_) rd⟩
    intro j hj
    apply w.frame
    have lim := dstFits he (show i < count a.preset by omega)
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at lim;omega)]
    unfold dst
    omega
  · intro q hq
    rw [w.frame q (by unfold Within dst at *;omega),h.frame q (by unfold Within at *;omega)]

theorem postHit {f : Memory} (h : available m a) (w : Prefix m a (count a.preset) f) :
    Post m a 0 f := by
  refine ⟨⟨fun _ _ => agrees,?_⟩,w.frame⟩
  rw [refEq,ite_eq_left h]
  refine ⟨rfl,fun i => ?_⟩
  change HoldsU64 f _ ((committee m a (index m a))[i.val]'i.isLt).toNat
  simp only [committee, Vector.getElem_ofFn]
  change HoldsU64 f _ (UInt64.ofNat (item m a i.val)).toNat
  rw [UInt64.toNat_ofNat_of_lt' (show item m a i.val < 2^64 from u64At_lt ..)]
  exact w.ok i.val i.isLt

theorem postBytes {f : Memory} (h : available m a)
    (eq : ∀ j, j < width a.preset → f (addr (a.out+j)) = m (addr (source m a+j)))
    (frame : ∀ q, ¬Writable a q → f q = m q) : Post m a 0 f := by
  apply postHit h
  refine ⟨fun i hi => ⟨u64At_lt ..,?_⟩,frame⟩
  unfold item u64At src dst
  generalize hn : 8*i = x
  have e : ∀ l j, j ≤ 8 → l+j ≤ 8 → readLE f (a.out+x+l) j = readLE m (source m a+x+l) j := by
    intro l j
    induction j generalizing l with
    | zero => simp [readLE]
    | succ j ih =>
      intro hj hk
      have t := eq (x+l) (by unfold width;omega)
      simp only [readLE, byteAt, Nat.add_assoc] at t ih ⊢
      rw [t,ih (l+1) (by omega) (by omega)]
  exact e 0 8 (by decide) (by decide)

def delta (m : Memory) (a : Args) := addr (epoch m a) + 1 - addr (nowEpoch m a)

theorem quotient (p : Preset) {n : Nat} (h : n < 2^64) :
    addr n >>> log2SlotsPerEpoch p = addr (n / slotsPerEpoch p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow,ComputeEpochAtSlot.slotsPerEpoch_eq_pow,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) h)]

theorem epochBound (m : Memory) (a : Args) : epoch m a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self ..) (u64At_lt ..)

theorem deltaOk (m : Memory) (a : Args) : (delta m a).toNat < 3 ↔
    nowEpoch m a ≤ epoch m a + 1 ∧ epoch m a ≤ nowEpoch m a + 1 := by
  have hc : current m a < 2^64 := u64At_lt ..
  have hr : requested m a < 2^64 := u64At_lt ..
  simp only [delta,BitVec.toNat_sub,BitVec.toNat_add,show (1 : Address).toNat = 1 from rfl,BitVec.toNat_ofNat,
    epoch,nowEpoch]
  cases a.preset <;> simp only [ComputeEpochAtSlot.slotsPerEpoch_eq_pow,log2SlotsPerEpoch,Nat.reducePow] <;> omega

theorem offsetEq (h : available m a) :
    (delta m a <<< log2SlotsPerEpoch a.preset) +
      (addr (requested m a) &&& addr (slotsPerEpoch a.preset - 1)) = addr (index m a) := by
  have hc : current m a < 2^64 := u64At_lt ..
  have hr : requested m a < 2^64 := u64At_lt ..
  have mask : (slotsPerEpoch a.preset - 1) < 2^64 := by cases a.preset <;> decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hr,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt mask,ComputeEpochAtSlot.slotsPerEpoch_eq_pow,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  simp only [delta,BitVec.toNat_sub,BitVec.toNat_add,show (1 : Address).toNat = 1 from rfl,BitVec.toNat_ofNat,
    available,epoch,nowEpoch,index] at h ⊢
  cases hp : a.preset <;> simp only [hp,ComputeEpochAtSlot.slotsPerEpoch_eq_pow,log2SlotsPerEpoch,Nat.reducePow] at h ⊢ <;> omega

theorem scaleEq (a : Args) (i : Nat) :
    addr i <<< shift a.preset = addr (i * width a.preset) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  have eq : BitVec.twoPow 64 (shift a.preset) = addr (width a.preset) := by cases a.preset <;> decide
  rw [eq,← BitVec.ofNat_mul]

def Inside (a : Args) (p : Nat) :=
  (a.state ≤ p ∧ p + 8 ≤ a.state + extent a.preset) ∨ p = a.slot ∨ p = a.config+112

theorem stateSize (p : Preset) : 48+8 ≤ extent p := by cases p <;> decide
theorem insideSrc (hit : available m a) {i : Nat} (hi : i < count a.preset) :
    Inside a (src m a i) := by
  have h := srcBounds hit
  unfold src
  unfold width at h
  left
  omega

theorem Inside.fits {p : Nat} (h : Inside a p) (he : Entry m a) : Fits p 8 := by
  have h1 := he.stateFits
  have h2 := he.slotFits
  have h3 := he.configFits
  unfold Inside Fits at *
  omega

theorem Inside.read {p : Nat} (h : Inside a p) (he : Entry m a) {i : Nat} (hi : i < 8) :
    Readable a (addr p + addr i) := by
  have hf := h.fits he
  unfold Fits at hf
  rw [← BitVec.ofNat_add]
  unfold Readable Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold Inside at h
  omega

theorem same {m' : Memory} (he : Entry m a)
    (hm : ∀ q, spec.readable m a q → ¬spec.secret m a q → m q = m' q) :
    current m a = current m' a ∧ requested m a = requested m' a ∧ forkEpoch m a = forkEpoch m' a := by
  have r {p : Nat} (hp : Inside a p) : u64At m p = u64At m' p := by
    apply AllZero.readLE_agree
    intro i hi
    apply hm _ _ (fun h => h)
    change Readable a (addr (p+i))
    simpa only [← BitVec.ofNat_add] using hp.read he hi
  have := stateSize a.preset
  exact ⟨r (Or.inl (by omega)),r (Or.inr (Or.inl rfl)),r (Or.inr (Or.inr rfl))⟩

end Lantern.Reference.GetPtc
