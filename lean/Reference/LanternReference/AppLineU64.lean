import EthLib.Base.Json.Document
import LanternReference.SeenSize
import LanternReference.GetBalanceAfterWithdrawals

namespace Lantern.Reference.AppLineU64

open Lantern.Models Lantern.Contract


/-- The input word and the line starting at its length word. -/
structure Args where
  preset : Preset
  value : Nat
  line : Nat
  num : Nat
  used : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.value,a.line]

/-- ETHLIB's integer rendering without a sign or exponent. -/
def decimal (v : Nat) := (EthLib.Base.Json.writeNumber ⟨Int.ofNat v,0⟩ "").toList

theorem decimal_eq (v : Nat) : decimal v = Nat.toDigits 10 v := by
  change ("" ++ v.repr).toList = _
  simp [Nat.toList_repr]

def width (v : Nat) := (decimal v).length
def digit (v i : Nat) := BitVec.ofNat 8 (decimal v)[i]!.toNat
def count (a : Args) := min (width a.num) (512-a.used)
def total (a : Args) := a.used + count a
def dst (a : Args) := a.line+8+a.used

structure Entry (m : Memory) (a : Args) : Prop where
  valueFit : Fits a.value 8
  valueAligned : a.value % 8 = 0
  lineFit : Fits a.line 520
  lineAligned : a.line % 8 = 0
  apart : Apart a.line 520 a.value 8
  numEq : u64At m a.value = a.num
  usedEq : u64At m a.line = a.used
  room : a.used ≤ 512

def Readable (a : Args) (p : Address) := Within a.value 8 p ∨ Within a.line 520 p

def Writable (a : Args) (p : Address) :=
  Within a.line 8 p ∨ Within (dst a) (count a) p

def ref (m : Memory) (a : Args) (f : Memory) :=
  let read := fun q => SeenSize.ethRead m q 8
  let used := read a.line
  let n := min (width (read a.value)) (512-used)
  HoldsU64 f a.line (used+n) ∧
  (∀ i < n, f (addr (a.line+8+used+i)) = digit (read a.value) i) ∧
  ∀ p, ¬(Within a.line 8 p ∨ Within (a.line+8+used) n p) → f p = m p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ref m a f

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_app_line_u64"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.line 520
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


theorem positive (v : Nat) : 0 < width v := by
  rw [width,decimal_eq];exact Nat.length_toDigits_pos

theorem width_le {v : Nat} (hv : v < 2^64) : width v ≤ 20 := by
  rw [width,decimal_eq,Nat.length_toDigits_le_iff (by decide) (by decide)]
  omega

theorem divide (v : Nat) :
    width v = (if v/10 = 0 then 0 else width (v/10)) + 1 := by
  simp only [width,decimal_eq]
  by_cases h : v < 10
  · rw [Nat.toDigits_of_lt_base h,ite_eq_left (by omega)]
    rfl
  · rw [Nat.toDigits_of_base_le (by decide) (by omega),ite_eq_right (by omega),List.length_append]
    rfl

theorem bounds (he : Entry m a) :
    a.line+520 ≤ 2^64 ∧ a.value+8 ≤ 2^64 ∧ a.used ≤ 512 ∧ a.num < 2^64 ∧
    0 < width a.num ∧ width a.num ≤ 20 ∧ count a ≤ width a.num ∧ total a ≤ 512 ∧
    dst a+count a ≤ a.line+520 ∧ count a ≤ 512 := by
  have := he.room
  have := he.lineFit
  have := he.valueFit
  have hn : a.num < 2^64 := he.numEq ▸ GetBalanceAfterWithdrawals.u64At_lt m a.value
  have := positive a.num
  have := width_le hn
  unfold Fits at *
  unfold total dst count
  omega

/-- After discarding the low digits, q represents exactly the first left digits. -/
structure Prefix (a : Args) (left q : Nat) : Prop where
  le : left ≤ width a.num
  bound : q < 2^64
  size : width q = left
  digits : decimal q = (decimal a.num).take left

theorem first (he : Entry m a) : Prefix a (width a.num) a.num :=
  ⟨Nat.le_refl _,(bounds he).2.2.2.1,rfl,by simp [width]⟩

variable {n v : Nat}

theorem Prefix.next (h : Prefix a (n+1) v) (hn : 0 < n) : Prefix a n (v/10) := by
  have sz := h.size
  rw [divide] at sz
  split at sz
  · omega
  next hv =>
    have hw : width (v/10) = n := by omega
    refine ⟨by have := h.le;omega, by have := h.bound;omega,hw,?_⟩
    have cut := congrArg (List.take n) h.digits
    rw [List.take_take,Nat.min_eq_left (by omega),decimal_eq v,
      Nat.toDigits_of_base_le (by decide) (by omega),← decimal_eq] at cut
    unfold width at hw
    rw [← hw,List.take_left] at cut
    rwa [hw] at cut

theorem Prefix.last (h : Prefix a (n+1) v) :
    (addr (v%10+48)).setWidth 8 = digit a.num n := by
  have get := congrArg (fun l : List Char => l[n]!) h.digits
  have hn : n < (decimal a.num).length := by have := h.le;unfold width at *;omega
  have eq : (decimal v)[n]! = (decimal a.num)[n]! := by
    rw [get]
    simp [List.getElem!_eq_getElem?_getD]
  rw [digit,← eq]
  have last : (decimal v)[n]! = (v%10).digitChar := by
    have sz := h.size
    rw [width,decimal_eq] at sz
    rw [decimal_eq]
    by_cases hv : v < 10
    · rw [Nat.toDigits_of_lt_base hv] at sz ⊢
      simp at sz
      rw [show n = 0 by omega,Nat.mod_eq_of_lt hv]
      rfl
    · rw [Nat.toDigits_of_base_le (by decide) (by omega)] at sz ⊢
      simp only [List.length_append,List.length_cons,List.length_nil] at sz
      rw [show n = (Nat.toDigits 10 (v/10)).length by omega]
      simp
  rw [last,Nat.toNat_digitChar_of_lt_ten (by omega),Nat.add_comm]
  simp [addr]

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
  bytes : ∀ j, n ≤ j → j < count a → f (addr (dst a+j)) = digit a.num j

theorem start (w : Write m a.line (total a) f) : Progress m a f (width a.num) :=
  ⟨fun p hp => w.frame p (fun h => hp (.inl h)),w.holds,fun _ _ _ => by unfold count at *;omega⟩

theorem skip {n : Nat} (h : Progress m a f (n+1)) (le : count a ≤ n) : Progress m a f n :=
  ⟨h.frame,h.length,fun _ _ _ => by omega⟩

theorem inRange {i b n : Nat} (hf : b+n ≤ 2^64) (hi : i < n) :
    Within b n (addr (b+i)) := by
  unfold Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem advance (he : Entry m a) {n : Nat} (h : Progress m a f (n+1)) (hi : n < count a)
    (byte : g (addr (dst a+n)) = digit a.num n)
    (keep : ∀ p, p ≠ addr (dst a+n) → g p = f p) : Progress m a g n := by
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
  · intro j hj hjc
    by_cases eq : j = n
    · subst j;exact byte
    · rw [keep _ (by
        intro same
        have := congrArg BitVec.toNat same
        unfold addr at this
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        omega)]
      exact h.bytes j (by omega) hjc

theorem after (he : Entry m a) (h : Progress m a f 0) : Post m a 0 f := by
  refine ⟨⟨rfl,?_⟩,h.frame⟩
  simp only [ref,SeenSize.ethRead_eq,← show ∀ p, u64At m p = readLE m p 8 from fun _ => rfl,
    he.numEq,he.usedEq]
  exact ⟨h.length,fun i hi => h.bytes i (Nat.zero_le _) hi,h.frame⟩

theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)


end Lantern.Reference.AppLineU64
