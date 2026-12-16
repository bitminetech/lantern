import LanternReference.SeenIndex
import LanternProofs.RISCV64.SeenIndex

noncomputable section

namespace Lantern.RISCV64.lantern_seen_index

abbrev machine := Lantern.RISCV64.SeenIndex.machine
abbrev stepBound := Lantern.RISCV64.SeenIndex.stepBound

theorem equal : Lantern.Reference.SeenIndex.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SeenIndex.equal

theorem publicTrace : Lantern.Reference.SeenIndex.spec.PublicTrace machine :=
  Lantern.RISCV64.SeenIndex.publicTrace

theorem controlTrace : Lantern.Reference.SeenIndex.ControlTrace machine
    Lantern.RISCV64.SeenIndex.controlExecution :=
  Lantern.RISCV64.SeenIndex.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenIndex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SeenIndex.nonVacuity

end Lantern.RISCV64.lantern_seen_index
