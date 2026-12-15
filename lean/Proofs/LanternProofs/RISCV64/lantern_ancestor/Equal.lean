import LanternReference.Ancestor
import LanternProofs.RISCV64.Ancestor

noncomputable section

namespace Lantern.RISCV64.lantern_ancestor

abbrev machine := Lantern.RISCV64.Ancestor.machine
abbrev stepBound := Lantern.RISCV64.Ancestor.stepBound

theorem equal : Lantern.Reference.Ancestor.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.Ancestor.equal

theorem publicTrace : Lantern.Reference.Ancestor.spec.PublicTrace machine :=
  Lantern.RISCV64.Ancestor.publicTrace

theorem controlTrace : Lantern.Reference.Ancestor.ControlTrace machine
    Lantern.RISCV64.Ancestor.controlExecution :=
  Lantern.RISCV64.Ancestor.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.Ancestor.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.Ancestor.nonVacuity

end Lantern.RISCV64.lantern_ancestor
