import LanternProofs.ARM64.lantern_metrics_observe.Equal
import LanternProofs.ARM64.lantern_metrics_observe.Witness

namespace Lantern.ARM64.lantern_metrics_observe

abbrev machine := Lantern.Proofs.ARM64.lantern_metrics_observe.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_metrics_observe.stepBound

theorem equal : Lantern.Reference.MetricsObserve.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_metrics_observe.equal

theorem publicTrace : Lantern.Reference.MetricsObserve.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_metrics_observe.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.MetricsObserve.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_metrics_observe.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_metrics_observe.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_metrics_observe.controlTrace

end Lantern.ARM64.lantern_metrics_observe
