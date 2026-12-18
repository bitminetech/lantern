import LanternReference.AppMetObs
import LanternProofs.RISCV64.AppMetObs

noncomputable section

namespace Lantern.RISCV64.lantern_app_met_obs

abbrev machine := Lantern.Proofs.RISCV64.AppMetObs.machine
abbrev stepBound := Lantern.Proofs.RISCV64.AppMetObs.stepBound

theorem equal : Lantern.Reference.AppMetObs.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.AppMetObs.equal

theorem publicTrace : Lantern.Reference.AppMetObs.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.AppMetObs.publicTrace

theorem controlTrace : Lantern.Reference.AppMetObs.ControlTrace machine
    Lantern.Proofs.RISCV64.AppMetObs.controlExecution :=
  Lantern.Proofs.RISCV64.AppMetObs.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppMetObs.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.AppMetObs.nonVacuity

end Lantern.RISCV64.lantern_app_met_obs
