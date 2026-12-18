import LanternReference.SrLayout
import LanternProofs.RISCV64.SrLayout

noncomputable section

namespace Lantern.RISCV64.lantern_sr_layout

abbrev machine := Lantern.Proofs.RISCV64.SrLayout.machine
abbrev stepBound := Lantern.Proofs.RISCV64.SrLayout.stepBound

theorem equal : Lantern.Reference.SrLayout.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.SrLayout.equal

theorem publicTrace : Lantern.Reference.SrLayout.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.SrLayout.publicTrace

theorem controlTrace : Lantern.Reference.SrLayout.ControlTrace machine
    Lantern.Proofs.RISCV64.SrLayout.controlExecution :=
  Lantern.Proofs.RISCV64.SrLayout.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SrLayout.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.SrLayout.nonVacuity

end Lantern.RISCV64.lantern_sr_layout
