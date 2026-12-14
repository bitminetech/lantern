import LanternReference.AppFork

namespace Lantern.Reference.NodeFork

open Lantern.Contract

abbrev Args := AppFork.Args
abbrev Entry := AppFork.Entry

/-- Interpret just the portable schedule prefix and leave all runtime fields outside the view. -/
def ref (m : Memory) (a : Args) : Option Nat :=
  let schedule := AppFork.scheduleAt m a.schedule
  let slot := UInt64.ofNat (u64At m a.slot)
  AppFork.number (schedule.forkAtEpoch
    (EthLib.Consensus.computeEpochAtSlot (AppFork.ethPreset a.preset) slot))

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = some (AppFork.select m a.schedule (AppFork.epoch a.preset (u64At m a.slot)) 7) :=
  AppFork.ref_eq_select m a

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ref m a = some (u64At m' a.out)

def spec : Spec Args :=
  { AppFork.spec with name := "lantern_node_fork", result := result }

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem equalOfApp {isa : Lantern.Models.Isa} {bound : Memory → Args → Nat} {machine : Machine Args}
    (shared : AppFork.spec.Equal isa bound machine) : spec.Equal isa bound machine := by
  intro e m a he ha
  obtain ⟨existsRun, everyRun⟩ := shared e m a he ha
  refine ⟨existsRun, ?_⟩
  intro f run executed
  obtain ⟨g, returned⟩ := everyRun f run executed
  exact ⟨⟨g.result, g.writes, g.reads, g.unchanged, g.rollback, g.noFailedEffects,
    g.calls, g.stack, g.steps, g.effects⟩, returned⟩

theorem capacity : spec.CapacityRulesOutTooSmall := AppFork.capacity

end Lantern.Reference.NodeFork
