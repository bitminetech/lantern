import LanternReference.SeenSize
import LanternReference.GetBalanceAfterWithdrawals

namespace Lantern.Reference.AppDvPut

open Lantern.Models Lantern.Contract


/-- The App lends the queue beginning at its used length. The descriptor
contains the source bias, the requested length and the queue capacity. -/
structure Args where
  preset : Preset
  bytes : Nat
  slice : Nat
  line : Nat
  offset : Nat
  size : Nat
  cap : Nat
  used : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.bytes,a.slice,a.line]
def count (a : Args) := min a.size (a.cap-a.used)
def Enough (a : Args) := a.size ≤ a.cap-a.used
def total (a : Args) := a.used + count a
def src (a : Args) := a.bytes+a.offset
def dst (a : Args) := a.line+8+a.used

structure Entry (m : Memory) (a : Args) : Prop where
  bytesFit : Fits a.bytes (a.offset+a.size)
  bytesAligned : a.bytes % 8 = 0
  bytesPtr : a.bytes < 2^64
  sliceFit : Fits a.slice 24
  sliceAligned : a.slice % 8 = 0
  lineFit : Fits a.line (8+a.cap)
  lineAligned : a.line % 8 = 0
  apart : Apart a.line (8+a.cap) a.bytes (a.offset+a.size)
  separate : Apart a.line (8+a.cap) a.slice 24
  offsetEq : u64At m a.slice = a.offset
  sizeEq : u64At m (a.slice+8) = a.size
  capEq : u64At m (a.slice+16) = a.cap
  usedEq : u64At m a.line = a.used
  start : a.offset < 8
  room : a.used ≤ a.cap

def Readable (a : Args) (p : Address) :=
  Within a.slice 24 p ∨ Within a.line (8+a.cap) p ∨ Within (src a) a.size p

def Writable (a : Args) (p : Address) :=
  Within a.line 8 p ∨ Within (dst a) (count a) p

/-- Decode the queue and descriptor with ETHLIB. Append a whole span or
leave all memory unchanged when the span exceeds the remaining room. -/
def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  let read := fun q => SeenSize.ethRead m q 8
  let used := read a.line
  let n := read (a.slice+8)
  (status = if n ≤ read (a.slice+16)-used then Status.OK else Status.BUFFER_TOO_SMALL) ∧
  if n ≤ read (a.slice+16)-used then
    HoldsU64 f a.line (used+n) ∧
    (∀ i < n, f (addr (a.line+8+used+i)) = m (addr (a.bytes+read a.slice+i))) ∧
    ∀ p, ¬(Within a.line 8 p ∨ Within (a.line+8+used) n p) → f p = m p
  else f = m

private theorem restore {m f : Memory} {status : Nat} (fits : Prop) [Decidable fits] (ok : Prop)
    (hr : (status = if fits then Status.OK else Status.BUFFER_TOO_SMALL) ∧
      (if fits then ok else f = m)) (bad : status ≠ 0) (p : Address) : f p = m p := by
  by_cases h : fits
  · exact (bad (hr.1.trans (ite_eq_left h))).elim
  · exact congrFun ((ite_eq_right h).mp hr.2 : f = m) p

theorem rollback {m f : Memory} {a : Args} {status : Nat}
    (hr : result m a status f) (bad : status ≠ 0) (p : Address) : f p = m p := by
  unfold result at hr
  exact restore _ _ hr bad p

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_app_dv_put"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.line (8+a.cap)
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun m a => SeenSize.ethRead m (a.slice+8) 8 ≤
    SeenSize.ethRead m (a.slice+16) 8 - SeenSize.ethRead m a.line 8
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ hs h
  dsimp only [spec, result] at hs h
  rw [h.1,ite_eq_left hs]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂




variable {a : Args} {m f g : Memory}


theorem bounds (he : Entry m a) :
    a.line+(8+a.cap) ≤ 2^64 ∧ a.slice+24 ≤ 2^64 ∧ src a+a.size ≤ 2^64 ∧
    a.used ≤ a.cap ∧ a.size < 2^64 ∧ count a ≤ a.size ∧
    total a ≤ a.cap ∧ dst a+count a ≤ a.line+(8+a.cap) ∧ count a ≤ a.cap := by
  have := he.room
  have := he.lineFit
  have := he.sliceFit
  have := he.bytesFit
  have := he.sizeEq ▸ GetBalanceAfterWithdrawals.u64At_lt m (a.slice+8)
  unfold Fits at *
  unfold src total dst count
  omega

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q


private theorem readLE_congr (m m' : Memory) (a b : Nat) :
    ∀ w, (∀ i < w, m' (addr (a + i)) = m (addr (b + i))) → readLE m' a w = readLE m b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : m' (addr a) = m (addr b) := by simpa using h 0 (by omega)
    have hb : byteAt m' a = byteAt m b := UInt8.eq_of_toBitVec_eq h0
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w :=
      readLE_congr m m' (a + 1) (b + 1) w fun i hi => by
        have hi' := h (i + 1) (by omega)
        rwa [show a + (i + 1) = (a + 1) + i by omega,
             show b + (i + 1) = (b + 1) + i by omega] at hi'
    simp [readLE, hb, htail]


structure Progress (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  enough : Enough a
  frame : ∀ p, ¬Writable a p → f p = m p
  length : HoldsU64 f a.line (total a)
  bytes : ∀ j < n, f (addr (dst a+j)) = m (addr (src a+j))

theorem empty (he : Entry m a) (ok : Enough a) (hz : count a = 0) : Progress m a m 0 :=
  ⟨ok,fun _ _ => rfl, by rw [total,hz,Nat.add_zero]; exact ⟨by have := bounds he;omega,he.usedEq⟩,
   fun _ hi => by omega⟩

theorem start (ok : Enough a) (w : Write m a.line (total a) f) : Progress m a f 0 :=
  ⟨ok,fun p hp => w.frame p (fun h => hp (.inl h)),w.holds,fun _ hi => by omega⟩

theorem inRange {i b n : Nat} (hf : b+n ≤ 2^64) (hi : i < n) :
    Within b n (addr (b+i)) := by
  unfold Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem readByte (he : Entry m a) {n : Nat} (h : Progress m a f n) (hi : n < count a) :
    f (addr (src a+n)) = m (addr (src a+n)) := by
  have hb := bounds he
  apply h.frame
  have hm := inRange hb.2.2.1 (show n < a.size by omega)
  have := he.apart
  unfold Apart at this
  unfold Writable Within dst
  unfold Within src at hm
  unfold total count dst src at *
  omega

theorem advance (he : Entry m a) {n : Nat} (h : Progress m a f n) (hi : n < count a)
    (byte : g (addr (dst a+n)) = f (addr (src a+n)))
    (keep : ∀ p, p ≠ addr (dst a+n) → g p = f p) : Progress m a g (n+1) := by
  have hb := bounds he
  have hm := inRange (show dst a+count a ≤ 2^64 by omega) hi
  refine ⟨h.enough,fun p hp => (keep p (fun eq => hp (.inr (eq.symm ▸ hm)))).trans (h.frame p hp),
    ⟨h.length.1,?_⟩,?_⟩
  · have eq : SameBytes f g a.line 8 := by
      intro i hlt
      apply keep
      have hi' := inRange (show a.line+8 ≤ 2^64 by omega) hlt
      intro same
      rw [same] at hi'
      unfold Within dst at *
      omega
    exact (readLE_congr f g a.line a.line 8 eq).trans h.length.2
  · intro j hj
    by_cases eq : j = n
    · subst j;exact byte.trans (readByte he h hi)
    · rw [keep _ (by
        intro same
        have := congrArg BitVec.toNat same
        unfold addr at this
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        omega)]
      exact h.bytes j (by omega)

theorem after (he : Entry m a) (h : Progress m a f (count a)) : Post m a 0 f := by
  have ok : a.size ≤ a.cap-a.used := h.enough
  have n : count a = a.size := Nat.min_eq_left ok
  refine ⟨?_,h.frame⟩
  simp only [result,SeenSize.ethRead_eq,← show ∀ p, u64At m p = readLE m p 8 from fun _ => rfl,
    he.sizeEq,he.capEq,he.usedEq,he.offsetEq,ite_eq_left ok]
  have hh := h.length
  have hb := h.bytes
  have hf := h.frame
  unfold total at hh
  unfold Writable at hf
  rw [n] at hh hb hf
  exact ⟨rfl,hh,hb,hf⟩

theorem rejected (he : Entry m a) (no : a.cap-a.used < a.size) : Post m a 1 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  simp only [result,SeenSize.ethRead_eq,← show ∀ p, u64At m p = readLE m p 8 from fun _ => rfl,
    he.sizeEq,he.capEq,he.usedEq,ite_eq_right (Nat.not_le.mpr no)]
  exact ⟨rfl,trivial⟩

theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)


end Lantern.Reference.AppDvPut
