import LanternReference.ConsensusEquality
import LanternReference.PubkeyCacheSize
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.SrClean

open Lantern.Models Lantern.Contract

/-- Borrowed fields of the active CacheTree and SrCtx. The capacity is
also supplied independently by the StateCache owner. -/
structure Args where
  preset : Preset
  capacity : Nat
  count : Nat
  old : Nat
  dirty : Nat
  leaves : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.capacity,a.count,a.old,a.dirty]

/-- The levels are laid out consecutively, rounding each level separately. -/
def bitmapWords (n : Nat) : Nat :=
  if n < 2 then n else (n+63)/64 + bitmapWords ((n+1)/2)
termination_by n
decreasing_by omega

theorem lastLevel (n : Nat) (small : n < 2) : bitmapWords n = n := by
  rw [bitmapWords,ite_eq_left small]

theorem moreLevels (n : Nat) (large : 2 ≤ n) :
    bitmapWords n = (n+63)/64 + bitmapWords ((n+1)/2) := by
  rw [bitmapWords,ite_eq_right (by omega)]

theorem bounded (n : Nat) : bitmapWords n ≤ n*2 := by
  by_cases h : n < 2
  · rw [lastLevel _ h];omega
  · have := bounded ((n+1)/2)
    rw [moreLevels n (by omega)]
    omega
termination_by n
decreasing_by omega

def extent (a : Args) := bitmapWords a.leaves*8
def atWord (a : Args) (j : Nat) := a.dirty+j*8

def Readable (a : Args) (p : Address) := Within a.capacity 8 p
def Writable (a : Args) (p : Address) :=
  Within a.count 8 p ∨ Within a.old 8 p ∨ Within a.dirty (extent a) p

structure Entry (m : Memory) (a : Args) : Prop where
  capAlign : a.capacity % 8 = 0
  capFit : Fits a.capacity 8
  countAlign : a.count % 8 = 0
  countFit : Fits a.count 8
  oldAlign : a.old % 8 = 0
  oldFit : Fits a.old 8
  dirtyAlign : a.dirty % 8 = 0
  dirtyFit : Fits a.dirty (extent a)
  apartCount : Apart a.count 8 a.capacity 8
  apartOld : Apart a.old 8 a.capacity 8
  apartDirty : Apart a.dirty (extent a) a.capacity 8
  counts : Apart a.count 8 a.old 8
  countDirty : Apart a.count 8 a.dirty (extent a)
  oldDirty : Apart a.old 8 a.dirty (extent a)
  capEq : u64At m a.capacity = a.leaves
  limit : a.leaves ≤ PubkeyCacheSize.validatorRegistryLimit a.preset

theorem leafBound {m : Memory} {a : Args} (he : Entry m a) : a.leaves ≤ 2^40 := by
  have lim (p : Preset) : PubkeyCacheSize.validatorRegistryLimit p = 2^40 := by cases p <;> decide
  exact Nat.le_trans he.limit (Nat.le_of_eq (lim _))

theorem wordBound {m : Memory} {a : Args} (he : Entry m a) : bitmapWords a.leaves < 2^64 := by
  have := leafBound he
  have := bounded a.leaves
  omega

theorem shr (x bits : Nat) (h : x < 2^64) : addr x >>> bits = addr (x/2^bits) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

def ref (m : Memory) (a : Args) := bitmapWords (ConsensusEquality.scalar m a.capacity).toNat

theorem refEq {m : Memory} {a : Args} (he : Entry m a) : ref m a = bitmapWords a.leaves := by
  rw [ref,ConsensusEquality.scalar,SeenSize.ethRead_eq]
  change bitmapWords (UInt64.ofNat (u64At m a.capacity)).toNat = _
  rw [UInt64.toNat_ofNat_of_lt' (SeenSize.u64At_lt _ _),he.capEq]

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 f a.count 0 ∧ HoldsU64 f a.old 0 ∧
    ∀ j, j < ref m a → HoldsU64 f (atWord a j) 0

def spec : Spec Args where
  name := "lantern_sr_clean"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Writable a x
  state := fun _ a x => Writable a x
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0


def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

variable {m f g : Memory} {a : Args} {j p v : Nat}

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

theorem Write.keep (w : Write m p v f) {t x : Nat} (old : HoldsU64 m t x)
    (ht : Fits t 8) (apart : Apart t 8 p 8) : HoldsU64 f t x := by
  refine ⟨old.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) old.2⟩
  intro j hj
  apply w.frame
  unfold Fits Within Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem fitsWord (he : Entry m a) (lt : j < bitmapWords a.leaves) : Fits (atWord a j) 8 := by
  have := he.dirtyFit
  unfold Fits at this ⊢
  unfold extent at this
  unfold atWord
  omega

theorem allowWord (lt : j < bitmapWords a.leaves) (q : Address) (h : Within (atWord a j) 8 q) :
    Writable a q := by
  right;right
  unfold Within at *
  unfold atWord at h
  unfold extent
  omega

structure Cleared (m : Memory) (a : Args) (j : Nat) (f : Memory) : Prop where
  count : HoldsU64 f a.count 0
  old : HoldsU64 f a.old 0
  words : ∀ i, i < j → HoldsU64 f (atWord a i) 0
  frame : ∀ q, ¬Writable a q → f q = m q

theorem start (he : Entry m a) (one : Write m a.count 0 f) (two : Write f a.old 0 g) :
    Cleared m a 0 g := by
  refine ⟨two.keep one.holds he.countFit he.counts,two.holds,by intro i h;omega,?_⟩
  intro q h
  exact (two.frame q (fun hw => h (.inr (.inl hw)))).trans (one.frame q (fun hw => h (.inl hw)))

theorem Cleared.next (h : Cleared m a j f) (he : Entry m a)
    (lt : j < bitmapWords a.leaves) (w : Write f (atWord a j) 0 g) : Cleared m a (j+1) g := by
  have hc := he.countDirty
  have ho := he.oldDirty
  unfold Apart extent at hc ho
  refine ⟨w.keep h.count he.countFit (by unfold Apart atWord;omega),
    w.keep h.old he.oldFit (by unfold Apart atWord;omega),?_,?_⟩
  · intro i hi
    by_cases eq : i = j
    · subst i;exact w.holds
    exact w.keep (h.words i (by omega)) (fitsWord he (by omega)) (by unfold Apart atWord;omega)
  intro q hq
  exact (w.frame q (fun hw => hq (allowWord lt q hw))).trans (h.frame q hq)

theorem Cleared.done (h : Cleared m a (bitmapWords a.leaves) f) (he : Entry m a) :
    result m a Status.OK f := by
  rw [result,refEq he]
  exact ⟨rfl,h.count,h.old,h.words⟩

theorem atNext (a : Args) (j : Nat) : atWord a j + 8 = atWord a (j+1) := by
  simp [atWord,Nat.succ_mul,Nat.add_assoc]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SrClean
