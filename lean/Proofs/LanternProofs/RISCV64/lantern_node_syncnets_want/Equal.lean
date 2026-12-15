import LanternReference.NodeSyncnetsWant
import LanternProofs.RISCV64.NodeSubscriptions

noncomputable section

namespace Lantern.RISCV64.lantern_node_syncnets_want

abbrev machine := Lantern.RISCV64.NodeSubscriptions.machine
abbrev stepBound := Lantern.RISCV64.NodeSubscriptions.stepBound

theorem equal : Lantern.Reference.NodeSyncnetsWant.spec.Equal .riscv64 stepBound machine :=
  by
  intro e m a he ha
  obtain ⟨ex,ok⟩ := Lantern.RISCV64.NodeSubscriptions.equal e m a he.1 ha
  refine ⟨ex,?_⟩
  intro f r h
  obtain ⟨g,ret⟩ := ok f r h
  exact ⟨⟨g.result,g.writes,g.reads,g.unchanged,g.rollback,g.noFailedEffects,g.calls,
    g.stack,g.steps,g.effects⟩,ret⟩

theorem publicTrace : Lantern.Reference.NodeSyncnetsWant.spec.PublicTrace machine :=
  fun x y m n a f g t u h k => Lantern.RISCV64.NodeSubscriptions.publicTrace x y m n a f g t u h.1 k.1

theorem controlTrace : Lantern.Reference.NodeSyncnetsWant.ControlTrace machine
    Lantern.RISCV64.NodeSubscriptions.controlExecution :=
  fun x y m n a f g t u h k => Lantern.RISCV64.NodeSubscriptions.controlTrace x y m n a f g t u h.1 k.1

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeSyncnetsWant.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeSubscriptions.nonVacuity1

end Lantern.RISCV64.lantern_node_syncnets_want
