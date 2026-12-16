import LanternReference.Ancestor

namespace Lantern.Reference.GetAncestor

open Lantern.Models Lantern.Contract
export Ancestor (Args)
open Ancestor (index payload code offset parent missing start inherited walk View Agrees Represents)

def width (a : Args) := if a.fork = .gloas then 16 else 8
def initial (m : Memory) (a : Args) := if a.fork = .gloas then payload m a else 2

def Readable (a : Args) (q : Address) :=
  Within a.store a.extent q ∨ Within a.node (width a) q ∨ Within a.slot 8 q

def Writable (a : Args) (q : Address) := Within a.out (width a) q

structure Entry (m : Memory) (a : Args) : Prop where
  storeFit : Fits a.store a.extent
  storeAligned : a.store % 8 = 0
  nodeFit : Fits a.node (width a)
  nodeAligned : a.node % 8 = 0
  slotFit : Fits a.slot 8
  slotAligned : a.slot % 8 = 0
  outFits : Fits a.out (width a)
  outAligned : a.out % 8 = 0
  apartStore : Apart a.out (width a) a.store a.extent
  apartNode : Apart a.out (width a) a.node (width a)
  apartSlot : Apart a.out (width a) a.slot 8
  extent : u64At m a.store = a.extent
  blocks : u64At m (a.store+264) = start
  count : u64At m (a.store+272) = a.size
  room : offset a a.size ≤ a.extent
  current : index m a < a.size
  valid : initial m a ≤ 2
  order : ∀ i, i < a.size → parent m a i = missing ∨ parent m a i < i
  status : ∀ i, i < a.size → parent m a i ≠ missing → inherited m a i ≤ 2

def ref (m : Memory) (a : Args) := walk m a a.size (index m a) (initial m a)

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = code (ref m a) ∧
    (∀ j q, ref m a = some (j,q) → j < a.size ∧ q ≤ 2 ∧
      HoldsU64 f a.out j ∧ (a.fork = .gloas → HoldsU64 f (a.out+8) q)) ∧
    (ref m a = none → ∀ x, Writable a x → f x = m x) ∧
    ∀ st : View a, Represents m a st → Agrees m a st (index m a) (initial m a) (ref m a)

def frame (a : Args) := if a.fork = .gloas then 16 else 64

def spec : Spec Args where
  name := "lantern_get_ancestor"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_ancestor"]
  effects := fun _ _ _ es => es = []
  stackBound isa m a := frame a + Ancestor.spec.stackBound isa m a

theorem agrees {m : Memory} {a : Args} (h : Entry m a) (st : View a) (hs : Represents m a st) :
    Agrees m a st (index m a) (initial m a) (ref m a) :=
  Ancestor.correspondsOrdered h.order st hs _ _ _ h.current h.current

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s f _ _ h
  have eq : s = code (ref m a) := h.1
  rw [eq]
  cases ref m a <;> simp [code,Status.OK,Status.INVALID_UNKNOWN_BLOCK,Status.BUFFER_TOO_SMALL]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.GetAncestor
