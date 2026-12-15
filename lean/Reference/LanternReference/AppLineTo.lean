import LanternReference.SeenSize
import LanternReference.GetBalanceAfterWithdrawals

namespace Lantern.Reference.AppLineTo

open Lantern.Models Lantern.Contract


/-- Source log, capacity word and destination text field. -/
structure Args where
  preset : Preset
  bytes : Nat
  slice : Nat
  line : Nat
  size : Nat
  room : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.bytes,a.slice,a.line]
def count (a : Args) := min a.size a.room
def total (a : Args) := count a
def src (a : Args) := a.bytes+8
def dst (a : Args) := a.line+8

structure Entry (m : Memory) (a : Args) : Prop where
  bytesFit : Fits a.bytes 520
  bytesAligned : a.bytes % 8 = 0
  sliceFit : Fits a.slice 8
  sliceAligned : a.slice % 8 = 0
  lineFit : Fits a.line (8+a.room)
  lineAligned : a.line % 8 = 0
  apart : Apart a.line (8+a.room) a.bytes 520
  separate : Apart a.line (8+a.room) a.slice 8
  sizeEq : u64At m a.bytes = a.size
  roomEq : u64At m a.slice = a.room
  length : a.size ≤ 512
  capacity : a.room = 128 ∨ a.room = 512

def Readable (a : Args) (p : Address) :=
  Within a.bytes 8 p ∨ Within a.slice 8 p ∨ Within (src a) (count a) p

def Writable (a : Args) (p : Address) :=
  Within a.line 8 p ∨ Within (dst a) (count a) p

/-- Decode the log length and capacity in little-endian order with ETHLIB.
Only the prefix that fits is copied, including when it is empty. -/
def ref (m : Memory) (a : Args) (f : Memory) :=
  let n := min (SeenSize.ethRead m a.bytes 8) (SeenSize.ethRead m a.slice 8)
  HoldsU64 f a.line n ∧
  (∀ i < n, f (addr (a.line+8+i)) = m (addr (a.bytes+8+i))) ∧
  ∀ p, ¬(Within a.line 8 p ∨ Within (a.line+8) n p) → f p = m p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ref m a f

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_app_line_to"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  change result m a status m' at h
  rw [h.1]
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
    a.line+8+a.room ≤ 2^64 ∧ a.slice+8 ≤ 2^64 ∧ src a+count a ≤ 2^64 ∧
    a.room ≤ 512 ∧ a.size < 2^64 ∧ count a ≤ a.size ∧
    total a ≤ 512 ∧ dst a+count a ≤ a.line+8+a.room ∧ count a ≤ 512 := by
  have := he.capacity
  have := he.length
  have := he.lineFit
  have := he.sliceFit
  have := he.bytesFit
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
  frame : ∀ p, ¬Writable a p → f p = m p
  length : HoldsU64 f a.line (total a)
  bytes : ∀ j < n, f (addr (dst a+j)) = m (addr (src a+j))

theorem start (w : Write m a.line (total a) f) : Progress m a f 0 :=
  ⟨fun p hp => w.frame p (fun h => hp (.inl h)),w.holds,fun _ hi => by omega⟩

theorem inRange {i b n : Nat} (hf : b+n ≤ 2^64) (hi : i < n) :
    Within b n (addr (b+i)) := by
  unfold Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem readByte (he : Entry m a) {n : Nat} (h : Progress m a f n) (hi : n < count a) :
    f (addr (src a+n)) = m (addr (src a+n)) := by
  have hb := bounds he
  apply h.frame
  have hm := inRange hb.2.2.1 hi
  have := he.apart
  unfold Apart at this
  unfold Writable Within dst
  unfold Within src at hm
  unfold count dst src at *
  omega

theorem advance (he : Entry m a) {n : Nat} (h : Progress m a f n) (hi : n < count a)
    (byte : g (addr (dst a+n)) = f (addr (src a+n)))
    (keep : ∀ p, p ≠ addr (dst a+n) → g p = f p) : Progress m a g (n+1) := by
  have hb := bounds he
  have hm := inRange (show dst a+count a ≤ 2^64 by omega) hi
  refine ⟨fun p hp => (keep p (fun eq => hp (.inr (eq.symm ▸ hm)))).trans (h.frame p hp),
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
  refine ⟨⟨rfl,?_⟩,h.frame⟩
  simp only [ref,SeenSize.ethRead_eq,← show ∀ p, u64At m p = readLE m p 8 from fun _ => rfl,
    he.sizeEq,he.roomEq]
  exact ⟨h.length,h.bytes,h.frame⟩



theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)


end Lantern.Reference.AppLineTo
