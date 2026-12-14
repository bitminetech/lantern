import LanternProofs.RISCV64.lantern_metrics_observe.Equal
import LanternProofs.RISCV64.lantern_metrics_observe.Witness

noncomputable section

namespace Lantern.RISCV64.lantern_metrics_observe

abbrev machine := Lantern.Proofs.RISCV64.lantern_metrics_observe.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_metrics_observe.stepBound

theorem equal : Lantern.Reference.MetricsObserve.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_metrics_observe.equal

theorem publicTrace : Lantern.Reference.MetricsObserve.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_metrics_observe.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.MetricsObserve.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_metrics_observe.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_metrics_observe.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_metrics_observe.controlTrace

end Lantern.RISCV64.lantern_metrics_observe
