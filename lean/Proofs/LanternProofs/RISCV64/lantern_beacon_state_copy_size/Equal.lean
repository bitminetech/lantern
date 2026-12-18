import LanternReference.StateCopySize
import LanternProofs.RISCV64.StateCopySize

noncomputable section

namespace Lantern.RISCV64.lantern_beacon_state_copy_size

abbrev machine := Lantern.Proofs.RISCV64.StateCopySize.machine
abbrev stepBound := Lantern.Proofs.RISCV64.StateCopySize.stepBound

theorem equal : Lantern.Reference.StateCopySize.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.StateCopySize.equal

theorem publicTrace : Lantern.Reference.StateCopySize.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.StateCopySize.publicTrace

theorem controlTrace : Lantern.Reference.StateCopySize.ControlTrace machine
    Lantern.Proofs.RISCV64.StateCopySize.controlExecution :=
  Lantern.Proofs.RISCV64.StateCopySize.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StateCopySize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.StateCopySize.nonVacuity

end Lantern.RISCV64.lantern_beacon_state_copy_size
