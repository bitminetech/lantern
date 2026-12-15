import LanternReference.SeenSize
import LanternReference.GetBalanceAfterWithdrawals

namespace Lantern.Reference.AppArgPath

open Lantern.Models Lantern.Contract


/-- The App lends the path length and payload starting at APP_PATH + 16. -/
structure Args where
  preset : Preset
  bytes : Nat
  slice : Nat
  path : Nat
  offset : Nat
  size : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.bytes,a.slice,a.path]
def count (a : Args) := if a.size < 4097 then a.size else 0
def total (a : Args) := min a.size 4097
def src (a : Args) := a.bytes+a.offset
def dst (a : Args) := a.path+8

structure Entry (m : Memory) (a : Args) : Prop where
  bytesFit : Fits a.bytes (a.offset+count a)
  bytesAligned : a.bytes % 8 = 0
  bytesPtr : a.bytes < 2^64
  sliceFit : Fits a.slice 16
  sliceAligned : a.slice % 8 = 0
  pathFit : Fits a.path 4104
  pathAligned : a.path % 8 = 0
  apart : Apart a.path 4104 a.bytes (a.offset+count a)
  separate : Apart a.path 4104 a.slice 16
  offsetEq : u64At m a.slice = a.offset
  sizeEq : u64At m (a.slice+8) = a.size

def Readable (a : Args) (p : Address) :=
  Within a.slice 16 p ∨ Within a.path 4104 p ∨ Within (src a) (count a) p

def Writable (a : Args) (p : Address) :=
  Within a.path 8 p ∨ Within (dst a) (count a) p

/-- Decode the Arg with ETHLIB. The length word signals an excessive path
to the shell without making a partial copy. -/
def ref (m : Memory) (a : Args) (f : Memory) :=
  let read := fun q => SeenSize.ethRead m q 8
  let size := read (a.slice+8)
  let n := if size < 4097 then size else 0
  HoldsU64 f a.path (min size 4097) ∧
  (∀ i < n, f (addr (a.path+8+i)) = m (addr (a.bytes+read a.slice+i))) ∧
  ∀ p, ¬(Within a.path 8 p ∨ Within (a.path+8) n p) → f p = m p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ref m a f

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_app_arg_path"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.path 4104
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
    a.path+4104 ≤ 2^64 ∧ a.slice+16 ≤ 2^64 ∧ src a+count a ≤ 2^64 ∧
    a.offset < 2^64 ∧ a.size < 2^64 ∧ count a ≤ a.size ∧
    total a ≤ 4097 ∧ dst a+count a ≤ a.path+4104 ∧ count a ≤ 4096 := by
  have := he.offsetEq ▸ GetBalanceAfterWithdrawals.u64At_lt m a.slice
  have := he.pathFit
  have := he.sliceFit
  have := he.bytesFit
  have := he.sizeEq ▸ GetBalanceAfterWithdrawals.u64At_lt m (a.slice+8)
  unfold Fits at *
  unfold src total dst count at *
  have lim := Nat.min_le_right a.size 4097
  by_cases h : a.size < 4097
  · simp only [ite_eq_left h] at *; omega
  · simp only [ite_eq_right h] at *; omega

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
  length : HoldsU64 f a.path (total a)
  bytes : ∀ j < n, f (addr (dst a+j)) = m (addr (src a+j))

theorem start (w : Write m a.path (total a) f) : Progress m a f 0 :=
  ⟨fun p hp => w.frame p (fun h => hp (.inl h)),w.holds,fun _ hi => by omega⟩

theorem offset_after (he : Entry m a) (h : Progress m a f 0) : u64At f a.slice = a.offset := by
  rw [← he.offsetEq]
  apply readLE_congr
  intro i hi
  apply h.frame
  have := he.separate
  have hb := bounds he
  unfold Apart at this
  unfold Writable Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold dst at *
  omega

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
  unfold total dst src at *
  omega

theorem advance (he : Entry m a) {n : Nat} (h : Progress m a f n) (hi : n < count a)
    (byte : g (addr (dst a+n)) = f (addr (src a+n)))
    (keep : ∀ p, p ≠ addr (dst a+n) → g p = f p) : Progress m a g (n+1) := by
  have hb := bounds he
  have hm := inRange (show dst a+count a ≤ 2^64 by omega) hi
  refine ⟨fun p hp => (keep p (fun eq => hp (.inr (eq.symm ▸ hm)))).trans (h.frame p hp),
    ⟨h.length.1,?_⟩,?_⟩
  · have eq : SameBytes f g a.path 8 := by
      intro i hlt
      apply keep
      have hi' := inRange (show a.path+8 ≤ 2^64 by omega) hlt
      intro same
      rw [same] at hi'
      unfold Within dst at *
      omega
    exact (readLE_congr f g a.path a.path 8 eq).trans h.length.2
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
    he.sizeEq,he.offsetEq]
  exact ⟨h.length,h.bytes,h.frame⟩

theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)


end Lantern.Reference.AppArgPath
