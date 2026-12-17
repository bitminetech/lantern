import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.AppApiRoom

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
def cell (a : Args) (i : Nat) := a.out+i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 24
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  disjoint : Apart a.out 8 a.view 24

def Readable (a : Args) (p : Address) := Within a.view 24 p
def Writable (a : Args) (p : Address) := Within a.out 8 p

/-- Payload capacity excludes the action-list header. ETHLIB decodes the
three public little-endian words. Oversize requests cannot be reserved. -/
def fits (m : Memory) (a : Args) : Prop :=
  SeenSize.ethRead m (a.view+16) 8 ≤ SeenSize.ethRead m a.view 8

def code (m : Memory) (a : Args) : Nat :=
  if SeenSize.ethRead m (a.view+16) 8 ≤ SeenSize.ethRead m a.view 8 then
    Status.OK else Status.BUFFER_TOO_SMALL

def ref (m : Memory) (a : Args) (_ : Nat) : Nat :=
  let used := SeenSize.ethRead m (a.view+8) 8
  if used + SeenSize.ethRead m (a.view+16) 8 ≤ SeenSize.ethRead m a.view 8 then used else 0

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = code m a ∧ (st = Status.OK → ∀ i < 1, HoldsU64 f (cell a i) (ref m a i))

theorem reserved (m : Memory) (a : Args) (ok : code m a = Status.OK) :
    ref m a 0 + SeenSize.ethRead m (a.view+16) 8 ≤ SeenSize.ethRead m a.view 8 := by
  simp only [code,Status.OK,Status.BUFFER_TOO_SMALL,ref] at *
  split at ok <;> split <;> omega

def spec : Spec Args where
  name := "lantern_app_api_room"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fits
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

variable {a : Args} {m m' m'' : Memory}

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st f _ h r
  change fits m a at h
  unfold fits at h
  rw [show st = code m a from r.1, code]
  simp only [h,ite_true]
  decide

theorem Entry.sub (he : Entry m a) {off : Nat} (h : off+8 ≤ 24) : Fits (a.view+off) 8 := by
  have := he.viewFit
  unfold Fits at *
  omega

theorem Entry.align (he : Entry m a) {off : Nat} (h : off % 8 = 0) : (a.view+off)%8 = 0 := by
  rw [Nat.add_mod,he.viewAligned,h]

theorem allowRead {off : Nat} (h : off+8 ≤ 24) {q : Address} (hp : Within (a.view+off) 8 q) :
    Readable a q := by
  unfold Readable Within at *;omega


theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 1) : Fits (cell a i) 8 := by
  have := he.outFit
  simp only [Fits,cell] at *
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  simp [cell,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 1) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  simp only [Writable,Within,cell] at *
  omega

theorem separated (_he : Entry m a) {i j : Nat} (hij : i < j) (_hj : j < 1) :
    Apart (cell a i) 8 (cell a j) 8 := by
  simp only [Apart,cell]
  omega

abbrev W := BitVec 64
def word (m : Memory) (p : Nat) := addr (u64At m p)
def status (m : Memory) (a : Args) : W :=
  if (word m a.view).toNat < (word m (a.view+16)).toNat then 1 else 0

def output (m : Memory) (a : Args) (_ : Nat) : W :=
  let used := word m (a.view+8)
  if (word m a.view - word m (a.view+16)).toNat < used.toNat then 0 else used

def value (m : Memory) (a : Args) (i : Nat) := (output m a i).toNat
theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

theorem decode (m : Memory) (p : Nat) : SeenSize.ethRead m p 8 = (word m p).toNat := by
  rw [SeenSize.ethRead_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]
  rfl



theorem status_eq (m : Memory) (a : Args) : (status m a).toNat = code m a := by
  simp only [code,decode,status,Status.OK,Status.BUFFER_TOO_SMALL]
  split <;> split <;> first | rfl | omega

theorem agrees (m : Memory) (a : Args) (ok : (status m a).toNat = Status.OK) :
    ref m a = value m a := by
  funext i
  simp only [status,Status.OK] at ok
  simp only [ref,decode,value,output,BitVec.toNat_sub]
  have := (word m a.view).isLt
  split at ok
  · exact False.elim ((by decide : (1 : W).toNat ≠ 0) ok)
  · split <;> split <;> omega

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (cell a j) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 1)
    (store : HoldsU64 m'' (cell a n) (value m a n))
    (outside : ∀ q, ¬Within (cell a n) 8 q → m'' q = m' q) :
    Filled m a (n+1) m'' := by
  constructor
  · intro q h
    exact (outside q (fun hw => h (offsetWrite hn hw))).trans (hc.frame q h)
  intro j hj
  by_cases e : j = n
  · subst j;exact store
  have h := hc.words j (by omega)
  refine ⟨h.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro i hi
  apply outside
  have := he.wordFit (show j < 1 by omega)
  have sep := separated he (show j < n by omega) hn
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 1 m') (_he : Entry m a) :
    result m a (status m a).toNat m' := by
  refine ⟨status_eq m a, fun ok => ?_⟩
  rw [agrees m a ok]
  exact hc.words

end Lantern.Reference.AppApiRoom
