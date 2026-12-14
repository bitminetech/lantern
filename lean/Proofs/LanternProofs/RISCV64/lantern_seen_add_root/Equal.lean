import LanternReference.SeenAddRoot
import LanternProofs.RISCV64.SeenAddRoot

noncomputable section

namespace Lantern.RISCV64.lantern_seen_add_root

abbrev machine := Lantern.RISCV64.SeenAddRoot.machine
abbrev stepBound := Lantern.RISCV64.SeenAddRoot.stepBound

theorem equal : Lantern.Reference.SeenAddRoot.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SeenAddRoot.equal

theorem publicTrace : Lantern.Reference.SeenAddRoot.spec.PublicTrace machine :=
  Lantern.RISCV64.SeenAddRoot.publicTrace

theorem controlTrace : Lantern.Reference.SeenAddRoot.ControlTrace machine
    Lantern.RISCV64.SeenAddRoot.controlExecution :=
  Lantern.RISCV64.SeenAddRoot.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenAddRoot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SeenAddRoot.nonVacuity

end Lantern.RISCV64.lantern_seen_add_root
