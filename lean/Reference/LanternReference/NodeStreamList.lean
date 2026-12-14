import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.NodeStreamList

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  preset : Preset
  response : Nat
  query : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.response,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.response 8 p ∨ Within a.query 24 p

structure Entry (m : Memory) (a : Args) : Prop where
  responseAligned : a.response % 8 = 0
  responseFit : Fits a.response 8
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 24
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.response 8
  apartQuery : Apart a.out 8 a.query 24
  offsetFit : 0 < u64At m a.response →
    u64At m (a.query+8) + (u64At m a.response - 1) * u64At m (a.query+16) < 2^64

/-- A zero response selects the inline list. Nonzero responses number the
rows from one. All offsets are measured from the base of the owning node. -/
def ref (m : Memory) (a : Args) : Nat :=
  let id := SeenSize.ethRead m a.response 8
  if id = 0 then SeenSize.ethRead m a.query 8
  else SeenSize.ethRead m (a.query+8) 8 + (id-1) * SeenSize.ethRead m (a.query+16) 8

def externalList (m : Memory) (a : Args) :=
  u64At m (a.query+8) + (u64At m a.response - 1) * u64At m (a.query+16)

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = if u64At m a.response = 0 then u64At m a.query else externalList m a := by
  simp only [ref,externalList,SeenSize.ethRead_eq,u64At]
  split <;> simp_all

theorem refBound {m : Memory} {a : Args} (h : Entry m a) : ref m a < 2^64 := by
  rw [ref_eq]
  split
  · exact SeenSize.u64At_lt _ _
  · exact h.offsetFit (by omega)

theorem zeroResponse (m : Memory) (a : Args) :
    addr (u64At m a.response) = 0 ↔ u64At m a.response = 0 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]
  rfl

theorem previous {n : Nat} (h : n ≠ 0) : addr n + (-1#64) = addr (n-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one,show addr (n+1) = addr n + addr 1 from BitVec.ofNat_add ..,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem offsetEq (m : Memory) (a : Args) (h : u64At m a.response ≠ 0) :
    addr (u64At m (a.query+8)) + (addr (u64At m a.response) + (-1#64)) *
      addr (u64At m (a.query+16)) = addr (externalList m a) := by
  rw [previous h,← BitVec.ofNat_mul,← BitVec.ofNat_add]; rfl

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_stream_list"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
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
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeStreamList
