import LanternReference.IsBuilderWithdrawalCredential
import LanternReference.SeenSize

namespace Lantern.Reference.UpgradeBuilderCount

open Lantern.Models Lantern.Contract EthLib.Base

/-- The owner supplies the extent of the Fulu pending deposit list. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  count : Nat
  deriving DecidableEq, Repr

def Args.stride (_ : Args) : Nat := 192

def argsList (a : Args) := [a.table,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table (a.count*a.stride) p ∨ Within a.query 16 p

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (a.count*a.stride)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 16
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (a.count*a.stride)
  apartQuery : Apart a.out 8 a.query 16
  countEq : u64At m (a.query+8) = a.count

def atIndex (a : Args) (i : Nat) := a.table + i*a.stride
def credential (a : Args) (i : Nat) := atIndex a i + 48

/-- The upgrade sizes its builder buffer for every pending deposit with
a builder credential, before deduplication or any other eligibility test. -/
def ref (m : Memory) (a : Args) : Nat :=
  ((List.range' 0 a.count).filter fun i =>
    IsBuilderWithdrawalCredential.isBuilderBool m ⟨credential a i,a.out⟩).length

def hit (m : Memory) (a : Args) (i : Nat) : Prop :=
  m (addr (credential a i)) = 0xb0#8

instance (m : Memory) (a : Args) (i : Nat) : Decidable (hit m a i) := by
  unfold hit
  infer_instance

def search (m : Memory) (a : Args) (i n : Nat) :=
  ((List.range' i n).filter fun j => decide (hit m a j)).length

theorem empty (m : Memory) (a : Args) (i : Nat) : search m a i 0 = 0 := rfl

theorem more (m : Memory) (a : Args) (i n v : Nat) :
    v + search m a i (n+1) =
      (if hit m a i then v+1 else v) + search m a (i+1) n := by
  by_cases eq : hit m a i
  · simp [search,List.range'_succ,eq,Nat.add_assoc,Nat.add_comm]
  · simp [search,List.range'_succ,eq]

theorem ref_eq (m : Memory) (a : Args) : ref m a = search m a 0 a.count := by
  simp only [ref,search,IsBuilderWithdrawalCredential.isBuilderBool_eq,hit]

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m (a.query+8)

theorem searchBound {m : Memory} {a : Args} (h : Entry m a) (i n : Nat)
    (total : i+n = a.count) : search m a i n < 2^64 := by
  have := countBound h
  have le : search m a i n ≤ n := by
    unfold search
    exact Nat.le_trans (List.length_filter_le ..) (by simp)
  omega

theorem fitAt {m : Memory} {a : Args} (_h : Entry m a) {i : Nat} (lt : i < a.count) :
    i*a.stride + 48 + 8 ≤ a.count*a.stride := by
  have le := Nat.mul_le_mul_right a.stride (show i+1 ≤ a.count from lt)
  rw [Nat.succ_mul] at le
  unfold Args.stride at *
  omega

theorem nextIndex (a : Args) (i : Nat) :
    atIndex a i + a.stride = atIndex a (i+1) := by
  simp only [atIndex,Nat.succ_mul,Nat.add_assoc]

theorem alignedAt {m : Memory} {a : Args} (h : Entry m a) (i : Nat) :
    credential a i % 8 = 0 := by
  simp [credential,atIndex,Nat.add_mod,Nat.mul_mod,h.tableAligned,Args.stride]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

theorem lowPrefix (m : Memory) (p : Nat) :
    ((addr (u64At m p) + (-176#64)) <<< (56 : Nat)) = 0 ↔ m (addr p) = 0xb0#8 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_shiftLeft,BitVec.toNat_add,word,← BitVec.toNat_inj (x := m (addr p))]
  rw [Nat.shiftLeft_eq,show (-176#64).toNat = 18446744073709551440 by decide,
    show (176#8).toNat = 176 by decide,show (0 : BitVec 64).toNat = 0 by decide,
    show u64At m p = (m (addr p)).toNat + 256 * readLE m (p+1) 7 from rfl]
  omega

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_upgrade_builder_count"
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

end Lantern.Reference.UpgradeBuilderCount
