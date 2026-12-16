import LanternReference.SeenSuperset
import LanternProofs.RISCV64.SeenSuperset

noncomputable section

namespace Lantern.RISCV64.lantern_seen_superset

abbrev machine := Lantern.RISCV64.SeenSuperset.machine
abbrev stepBound := Lantern.RISCV64.SeenSuperset.stepBound

theorem equal : Lantern.Reference.SeenSuperset.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.SeenSuperset.equal

theorem publicTrace : Lantern.Reference.SeenSuperset.spec.PublicTrace machine :=
  Lantern.RISCV64.SeenSuperset.publicTrace

theorem controlTrace : Lantern.Reference.SeenSuperset.ControlTrace machine
    Lantern.RISCV64.SeenSuperset.controlExecution :=
  Lantern.RISCV64.SeenSuperset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenSuperset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.SeenSuperset.nonVacuity

end Lantern.RISCV64.lantern_seen_superset
