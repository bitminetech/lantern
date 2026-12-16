import EthLib.Base.Json.Document
import LanternReference.SeenSize
import LanternReference.GetBalanceAfterWithdrawals

namespace Lantern.Reference.AppDigits

open Lantern.Models Lantern.Contract

/-- Two input words followed by the fixed-width decimal output. -/
structure Args where
  preset : Preset
  value : Nat
  len : Nat
  out : Nat
  num : Nat
  size : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.value,a.len,a.out]

/-- ETHLIB's integer rendering without a sign or exponent. -/
def decimal (v : Nat) := (EthLib.Base.Json.writeNumber ⟨Int.ofNat v,0⟩ "").toList

theorem decimal_eq (v : Nat) : decimal v = Nat.toDigits 10 v := by
  change ("" ++ v.repr).toList = _
  simp [Nat.toList_repr]

/-- Index ETHLIB's decimal text from its right edge, padding with zeros. -/
def place (v i : Nat) := BitVec.ofNat 8 ((decimal v).reverse[i]?.getD '0').toNat
def digit (v size i : Nat) := place v (size-1-i)
abbrev count (a : Args) := a.size
abbrev dst (a : Args) := a.out

structure Entry (m : Memory) (a : Args) : Prop where
  valueFit : Fits a.value 8
  valueAligned : a.value % 8 = 0
  lenFit : Fits a.len 8
  lenAligned : a.len % 8 = 0
  outFit : Fits a.out a.size
  outAligned : a.out % 8 = 0
  apartValue : Apart a.out a.size a.value 8
  apartLen : Apart a.out a.size a.len 8
  numEq : u64At m a.value = a.num
  sizeEq : u64At m a.len = a.size
  positive : 0 < a.size

def Readable (a : Args) (p : Address) := Within a.value 8 p ∨ Within a.len 8 p
def Writable (a : Args) (p : Address) := Within (dst a) (count a) p

def ref (m : Memory) (a : Args) (f : Memory) :=
  let v := SeenSize.ethRead m a.value 8
  let n := SeenSize.ethRead m a.len 8
  (∀ i < n, f (addr (a.out+i)) = digit v n i) ∧
  ∀ p, ¬Within a.out n p → f p = m p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ref m a f

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_app_digits"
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
    dst a + count a ≤ 2^64 ∧ a.value+8 ≤ 2^64 ∧ a.len+8 ≤ 2^64 ∧ a.num < 2^64 ∧
    0 < count a ∧ count a < 2^64 :=
  ⟨he.outFit,he.valueFit,he.lenFit,he.numEq ▸ GetBalanceAfterWithdrawals.u64At_lt m a.value,
   he.positive,by rw [count,← he.sizeEq];exact GetBalanceAfterWithdrawals.u64At_lt m a.len⟩

theorem place_next (v i : Nat) : place v (i+1) = place (v/10) i := by
  unfold place
  rw [decimal_eq,decimal_eq]
  by_cases h : v < 10
  · rw [Nat.toDigits_of_lt_base h,show v/10 = 0 by omega,Nat.toDigits_of_lt_base (by decide : 0 < 10)]
    cases i <;> rfl
  · rw [Nat.toDigits_of_base_le (by decide) (by omega)]
    simp

theorem place_zero (v : Nat) : (addr (v%10+48)).setWidth 8 = place v 0 := by
  have eq : ((decimal v).reverse[0]?.getD '0') = (v%10).digitChar := by
    rw [decimal_eq]
    by_cases h : v < 10
    · rw [Nat.toDigits_of_lt_base h,Nat.mod_eq_of_lt h]
      rfl
    · rw [Nat.toDigits_of_base_le (by decide) (by omega)]
      simp
  rw [place,eq,Nat.toNat_digitChar_of_lt_ten (by omega),Nat.add_comm]
  simp [addr]

structure Prefix (a : Args) (left q : Nat) : Prop where
  le : left ≤ count a
  bound : q < 2^64
  digits : ∀ j < left, digit q left j = digit a.num (count a) j

theorem first (he : Entry m a) : Prefix a (count a) a.num :=
  ⟨Nat.le_refl _,(bounds he).2.2.2.1,fun _ _ => rfl⟩

variable {n v : Nat}

theorem Prefix.next (h : Prefix a (n+1) v) : Prefix a n (v/10) := by
  refine ⟨by have := h.le;omega,by have := h.bound;omega,?_⟩
  intro j hj
  rw [← h.digits j (by omega),digit,digit,show n+1-1-j = (n-1-j)+1 by omega,place_next]

theorem Prefix.last (h : Prefix a (n+1) v) :
    (addr (v%10+48)).setWidth 8 = digit a.num (count a) n := by
  rw [← h.digits n (by omega),digit,show n+1-1-n = 0 by omega,place_zero]

structure Progress (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  frame : ∀ p, ¬Writable a p → f p = m p
  bytes : ∀ j, n ≤ j → j < count a → f (addr (dst a+j)) = digit a.num (count a) j

theorem start (m : Memory) (a : Args) : Progress m a m (count a) :=
  ⟨fun _ _ => rfl,fun _ _ _ => by omega⟩

theorem inRange {i b n : Nat} (hf : b+n ≤ 2^64) (hi : i < n) :
    Within b n (addr (b+i)) := by
  unfold Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem advance (he : Entry m a) {n : Nat} (h : Progress m a f (n+1)) (hi : n < count a)
    (byte : g (addr (dst a+n)) = digit a.num (count a) n)
    (keep : ∀ p, p ≠ addr (dst a+n) → g p = f p) : Progress m a g n := by
  have hb := bounds he
  have hm := inRange (show dst a+count a ≤ 2^64 by omega) hi
  refine ⟨fun p hp => (keep p (fun eq => hp (eq.symm ▸ hm))).trans (h.frame p hp),?_⟩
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
    he.numEq,he.sizeEq]
  exact ⟨fun i hi => h.bytes i (Nat.zero_le _) hi,h.frame⟩

theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)


end Lantern.Reference.AppDigits
