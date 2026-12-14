import EthLib.Consensus.Containers.Block
import LanternReference.NodeBuilders
import LanternReference.SeenSize

namespace Lantern.Reference.BlockBodyOperationLimits

open Lantern.Models Lantern.Contract EthLib.Serialization.Ssz

structure Args where
  preset : Preset
  view : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view]

/-- Accessible fixed part of the Gloas container, independent of its stored lengths. -/
def extent : Preset → Nat
  | .mainnet => 512
  | .minimal => 456

structure Entry (_m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view (extent a.preset)

/-- Recover the SSZ bound from the ETHLIB type even for malformed wire counts
for which no value of that type can be constructed. -/
private def listBound {s f : EthLib.Base.Fork} {α : Type} {n : Nat} {p : Option Nat}
    (_data : ForkList s f α n p → Array α) : Option Nat := forkLimit s f n p

private def progressiveBound {α : Type} {n : Nat}
    (_data : LimitedProgressiveList α n → Array α) : Option Nat := some n

def bounds (preset : Preset) : List (Option Nat) :=
  let p := NodeBuilders.toEthLibPreset preset
  [listBound (fun x : EthLib.Consensus.ProposerSlashings p .glamsterdam => x.data),
   listBound (fun x : EthLib.Consensus.AttesterSlashings p .glamsterdam => x.data),
   listBound (fun x : EthLib.Consensus.Attestations p .glamsterdam => x.data),
   listBound (fun x : EthLib.Consensus.Deposits p .glamsterdam => x.data),
   listBound (fun x : EthLib.Consensus.VoluntaryExits p .glamsterdam => x.data),
   listBound (fun x : EthLib.Consensus.BLSToExecutionChanges p .glamsterdam => x.data),
   progressiveBound (fun x : EthLib.Consensus.PayloadAttestations p => x.data)]

theorem bounds_eq (p : Preset) : bounds p = [16, 1, 8, 0, 16, 16, 4].map some := by
  cases p <;> decide

def offsets : Preset → List Nat
  | .mainnet => [216, 232, 248, 264, 280, 456, 488]
  | .minimal => [216, 232, 248, 264, 280, 400, 432]

theorem layout (p : Preset) :
    (offsets p).length = (bounds p).length ∧
    ∀ i ∈ offsets p, i % 8 = 0 ∧ i + 8 ≤ extent p := by
  cases p <;> decide

def reference (p : Preset) (counts : List Nat) : Nat :=
  if counts.length = (bounds p).length ∧
      ((bounds p).zip counts).all (fun (limit, count) => withinBound limit count) then
    Status.OK
  else Status.GOSSIP_REJECT

def ref (m : Memory) (a : Args) :=
  reference a.preset ((offsets a.preset).map fun i => SeenSize.ethRead m (a.view + i) 8)

/-- The first excess count determines the return path. -/
def check (m : Memory) (v : Nat) : List (Nat × Nat) → Nat
  | [] => Status.OK
  | (i, limit) :: rest =>
    if limit < u64At m (v + i) then Status.GOSSIP_REJECT else check m v rest

def tests (p : Preset) := (offsets p).zip [16, 1, 8, 0, 16, 16, 4]

private theorem branch (p q : Prop) [Decidable p] [Decidable q] (x y : Nat) :
    (if p ∧ q then x else y) = if p then (if q then x else y) else y := by
  by_cases hp : p <;> simp [hp]

theorem ref_eq (m : Memory) (a : Args) : ref m a = check m a.view (tests a.preset) := by
  unfold ref reference tests
  rw [bounds_eq]
  cases a.preset <;>
    simp [offsets, List.zip, withinBound, SeenSize.ethRead_eq, check, u64At, ← Nat.not_lt, branch, ite_not] <;> rfl

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = ref m a ∧ m' = m

def spec : Spec Args where
  name := "lantern_verify_block_body_operation_limits"
  entry := Entry
  readable := fun _ a x => Within a.view (extent a.preset) x
  writable := fun _ _ _ => False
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

  have hz : status = ref m a := h.1
  rw [hz]
  unfold ref reference
  split <;> decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.BlockBodyOperationLimits
