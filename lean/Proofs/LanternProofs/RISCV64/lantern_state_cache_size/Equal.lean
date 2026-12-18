import LanternReference.StateCacheSize
import LanternProofs.RISCV64.StateCacheSize

noncomputable section

namespace Lantern.RISCV64.lantern_state_cache_size

abbrev machine := Lantern.Proofs.RISCV64.StateCacheSize.machine
abbrev stepBound := Lantern.Proofs.RISCV64.StateCacheSize.stepBound

theorem equal : Lantern.Reference.StateCacheSize.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.StateCacheSize.equal

theorem publicTrace : Lantern.Reference.StateCacheSize.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.StateCacheSize.publicTrace

theorem controlTrace : Lantern.Reference.StateCacheSize.ControlTrace machine
    Lantern.Proofs.RISCV64.StateCacheSize.controlExecution :=
  Lantern.Proofs.RISCV64.StateCacheSize.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StateCacheSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.StateCacheSize.nonVacuity

end Lantern.RISCV64.lantern_state_cache_size
