import LanternReference.StateCacheInit
import LanternProofs.RISCV64.StateCacheInit

noncomputable section

namespace Lantern.RISCV64.lantern_state_cache_init

abbrev machine := Lantern.Proofs.RISCV64.StateCacheInit.machine
abbrev stepBound := Lantern.Proofs.RISCV64.StateCacheInit.stepBound

theorem equal : Lantern.Reference.StateCacheInit.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.StateCacheInit.equal

theorem publicTrace : Lantern.Reference.StateCacheInit.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.StateCacheInit.publicTrace

theorem controlTrace : Lantern.Reference.StateCacheInit.ControlTrace machine
    Lantern.Proofs.RISCV64.StateCacheInit.controlExecution :=
  Lantern.Proofs.RISCV64.StateCacheInit.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StateCacheInit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.StateCacheInit.nonVacuity

end Lantern.RISCV64.lantern_state_cache_init
