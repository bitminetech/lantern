import LanternReference.CheckpointIs
import LanternReference.UpdateCheckpoints

namespace Lantern.Reference.FinalizedIsAncestor

open Lantern.Models Lantern.Contract
export CheckpointIs (Args)

def Entry (m : Memory) (a : Args) := CheckpointIs.Entry m a ∧ a.slot = a.store + 64

def Represents (m : Memory) (a : Args) (st : Ancestor.View a) :=
  Ancestor.Represents m a st ∧
  st.finalizedCheckpoint = UpdateCheckpoints.checkpointAt m (a.store + 64)

def Agrees (m : Memory) (a : Args) (st : Ancestor.View a) : Prop :=
  let cp := st.finalizedCheckpoint
  match st.getCheckpointBlock (Ancestor.root m a (Ancestor.index m a)) cp.epoch with
  | .ok r => CheckpointIs.ref m a = (Status.OK, some (if r = cp.root then 1 else 0))
  | .error (.arith _) => CheckpointIs.ref m a = (Status.INVALID_OVERFLOW, none)
  | .error (.unknownBlock _) => CheckpointIs.ref m a = (Status.INVALID_UNKNOWN_BLOCK, none)
  | .error _ => False

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  CheckpointIs.result m a status f ∧ ∀ st, Represents m a st → Agrees m a st

def spec : Spec Args := { CheckpointIs.spec with
  name := "lantern_finalized_is_ancestor"
  entry := Entry
  result := result }

theorem capacity : spec.CapacityRulesOutTooSmall :=
  fun m a s f he hs hr => CheckpointIs.capacity m a s f he.1 hs hr.1

theorem agrees {m : Memory} {a : Args} (he : Entry m a)
    (st : Ancestor.View a) (hs : Represents m a st) : Agrees m a st := by
  unfold Agrees
  rw [hs.2,← he.2]
  exact CheckpointIs.agrees he.1 st hs.1

theorem liftEqual {isa : Isa} {bound : Memory → Args → Nat} {machine : Machine Args}
    (proof : CheckpointIs.spec.Equal isa bound machine) : spec.Equal isa bound machine := by
  intro e m a he ha
  obtain ⟨existsRun,allRuns⟩ := proof e m a he.1 ha
  refine ⟨existsRun,?_⟩
  intro f r ex
  obtain ⟨g,ret⟩ := allRuns f r ex
  exact ⟨⟨⟨g.result,agrees he⟩,g.writes,g.reads,g.unchanged,g.rollback,g.noFailedEffects,
    g.calls,g.stack,g.steps,g.effects⟩,ret⟩

theorem liftPublic {machine : Machine Args} (proof : CheckpointIs.spec.PublicTrace machine) :
    spec.PublicTrace machine := by
  intro e b m n a f g r t h k
  exact proof e b m n a f g r t h.1 k.1

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.FinalizedIsAncestor
