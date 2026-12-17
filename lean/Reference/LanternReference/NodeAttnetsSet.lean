import EthLib.Base.Uint64
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeAttnetsSet

open Lantern.Models Lantern.Contract

structure Args where
  requested : Nat
  current : Nat
  seq : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.requested,a.current,a.seq]

structure Entry (_ : Memory) (a : Args) : Prop where
  requestFit : Fits a.requested 8
  requestAligned : a.requested % 8 = 0
  currentFit : Fits a.current 8
  currentAligned : a.current % 8 = 0
  seqFit : Fits a.seq 8
  seqAligned : a.seq % 8 = 0
  requestApart : Apart a.requested 8 a.current 8
  seqApart : Apart a.requested 8 a.seq 8
  separate : Apart a.current 8 a.seq 8

def Writable (a : Args) (p : Address) := Within a.current 8 p ∨ Within a.seq 8 p
def Readable (a : Args) (p : Address) := Within a.requested 8 p ∨ Writable a p

/-- ETHLIB decodes the old and new masks and the metadata sequence number.
Advance the sequence on change only, using the checked metadata increment. -/
def ref (m : Memory) (a : Args) : Nat × Nat × Nat :=
  let wanted := SeenSize.ethRead m a.requested 8
  let old := SeenSize.ethRead m a.current 8
  let n := SeenSize.ethRead m a.seq 8
  if wanted = old then (Status.OK, old, n) else
    match EthLib.Base.Uint64.addChecked (UInt64.ofNat n) 1 with
    | .ok k => (Status.OK, wanted, k.toNat)
    | .error _ => (Status.INVALID_OVERFLOW, old, n)

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  let t := ref m a
  st = t.1 ∧ HoldsU64 f a.current t.2.1 ∧ HoldsU64 f a.seq t.2.2

def spec : Spec Args where
  name := "lantern_node_attnets_set"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ => Writable
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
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

inductive Path where
  | same | full | update
  deriving DecidableEq

def wanted (m : Memory) (a : Args) := addr (u64At m a.requested)
def old (m : Memory) (a : Args) := addr (u64At m a.current)
def bumped (m : Memory) (a : Args) := addr (u64At m a.seq) + 1

def route (m : Memory) (a : Args) : Path :=
  if wanted m a = old m a then .same else if bumped m a = 0 then .full else .update

def codeOf (p : Path) : Nat := if p = .full then Status.INVALID_OVERFLOW else Status.OK

theorem agrees (m : Memory) (a : Args) :
    ref m a = (codeOf (route m a), if route m a = .update then
      ((wanted m a).toNat, (bumped m a).toNat) else (u64At m a.current, u64At m a.seq)) := by
  have norm (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
  have h : wanted m a = old m a ↔ u64At m a.requested = u64At m a.current := by
    rw [wanted,old,← BitVec.toNat_inj,norm,norm]
  have hn := SeenSize.u64At_lt m a.seq
  have he : (UInt64.ofNat (u64At m a.seq)).toNat = u64At m a.seq :=
    UInt64.toNat_ofNat_of_lt' hn
  have inc : (bumped m a).toNat = (u64At m a.seq + 1) % 2^64 := by
    rw [bumped,BitVec.toNat_add,norm];rfl
  have z : bumped m a = 0 ↔ ¬ u64At m a.seq + 1 < 2^64 := by
    rw [← BitVec.toNat_inj,inc];change _ = 0 ↔ _;omega
  have eth (p : Nat) : SeenSize.ethRead m p 8 = u64At m p := SeenSize.ethRead_eq _ _ _
  simp only [ref, eth, route, h, z, EthLib.Base.Uint64.addChecked, he,
    show (1 : UInt64).toNat = 1 from rfl]
  by_cases same : u64At m a.requested = u64At m a.current
  · simp [same,codeOf]
  by_cases ok : u64At m a.seq + 1 < 2^64
  · simp only [same,ok,not_true_eq_false,ite_true,ite_false,inc,wanted,norm]
    simp [codeOf,UInt64.toNat_add,he]
  · simp only [same,ok,not_false_eq_true,ite_true,ite_false];rfl

private theorem admissibleCode (p : Path) : codeOf p ≠ Status.BUFFER_TOO_SMALL := by
  cases p <;> decide

private theorem fstCode {t : Nat × Nat × Nat} {p : Path} {pair : Nat × Nat}
    (h : t = (codeOf p, pair)) (st : Nat) (hs : st = t.1) : st ≠ Status.BUFFER_TOO_SMALL := by
  rw [hs,h]
  exact admissibleCode p

private theorem statusOK (m : Memory) (a : Args) (st : Nat) (f : Memory)
    (h : result m a st f) : st ≠ Status.BUFFER_TOO_SMALL :=
  fstCode (t := ref m a) (p := route m a) (agrees m a) st h.1

theorem capacity : spec.CapacityRulesOutTooSmall := fun m a st f _ _ => statusOK m a st f

structure Post (m : Memory) (a : Args) (st : Nat) (f : Memory) : Prop where
  ok : result m a st f
  frame : ∀ p, ¬Writable a p → f p = m p
  rollback : st ≠ Status.OK → ∀ p, Writable a p → f p = m p

theorem noWrite {p : Path} (h : route m a = p) (hn : p ≠ .update) :
    Post m a (codeOf p) m := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ _ => rfl⟩
  rw [result, agrees, h, ite_eq_right hn]
  exact ⟨rfl,⟨SeenSize.u64At_lt _ _,rfl⟩,⟨SeenSize.u64At_lt _ _,rfl⟩⟩

theorem changed (he : Entry m a) (h : route m a = .update)
    (w : HoldsU64 m' a.current (wanted m a).toNat)
    (first : ∀ p, ¬Within a.current 8 p → m' p = m p)
    (n : HoldsU64 m'' a.seq (bumped m a).toNat)
    (last : ∀ p, ¬Within a.seq 8 p → m'' p = m' p) :
    Post m a 0 m'' := by
  refine ⟨?_,fun p hp => (last p (fun h => hp (.inr h))).trans (first p (fun h => hp (.inl h))),
    fun hn => (hn rfl).elim⟩
  rw [result,agrees,h,ite_eq_left rfl]
  refine ⟨rfl,⟨w.1, Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) w.2⟩,n⟩
  intro i hi
  apply last
  have := he.currentFit
  have sep := he.separate
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem sameRoute (he : Entry m a) (hp : ∀ q, Readable a q → m q = m' q) :
    route m a = route m' a := by
  have read (p : Nat) (fit : Fits p 8) (allow : ∀ q, Within p 8 q → Readable a q) :
      u64At m p = u64At m' p := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro i hi
    apply hp
    apply allow
    unfold Fits at fit
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  unfold route wanted old bumped
  rw [read _ he.requestFit (fun _ h => .inl h),
    read _ he.currentFit (fun _ h => .inr (.inl h)),read _ he.seqFit (fun _ h => .inr (.inr h))]

end Lantern.Reference.NodeAttnetsSet
