import LanternReference.NodeSubnetsWant
import LanternProofs.ARM64.NodeSubscriptions

namespace Lantern.ARM64.lantern_node_subnets_want

abbrev machine := Lantern.ARM64.NodeSubscriptions.machine
abbrev stepBound := Lantern.ARM64.NodeSubscriptions.stepBound

theorem equal : Lantern.Reference.NodeSubnetsWant.spec.Equal .arm64 stepBound machine :=
  by
  intro e m a he ha
  obtain ⟨ex,ok⟩ := Lantern.ARM64.NodeSubscriptions.equal e m a he.1 ha
  refine ⟨ex,?_⟩
  intro f r h
  obtain ⟨g,ret⟩ := ok f r h
  exact ⟨⟨g.result,g.writes,g.reads,g.unchanged,g.rollback,g.noFailedEffects,g.calls,
    g.stack,g.steps,g.effects⟩,ret⟩

theorem publicTrace : Lantern.Reference.NodeSubnetsWant.spec.PublicTrace machine :=
  fun x y m n a f g t u h k => Lantern.ARM64.NodeSubscriptions.publicTrace x y m n a f g t u h.1 k.1

theorem controlTrace : Lantern.Reference.NodeSubnetsWant.ControlTrace machine
    Lantern.ARM64.NodeSubscriptions.controlExecution :=
  fun x y m n a f g t u h k => Lantern.ARM64.NodeSubscriptions.controlTrace x y m n a f g t u h.1 k.1

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeSubnetsWant.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeSubscriptions.nonVacuity0

end Lantern.ARM64.lantern_node_subnets_want
