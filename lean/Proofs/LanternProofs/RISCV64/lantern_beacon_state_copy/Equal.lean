import LanternReference.BeaconStateCopy
import LanternProofs.RISCV64.BeaconStateCopy

noncomputable section

namespace Lantern.RISCV64.lantern_beacon_state_copy

abbrev machine := Lantern.Proofs.RISCV64.BeaconStateCopy.machine
abbrev stepBound := Lantern.Proofs.RISCV64.BeaconStateCopy.stepBound

theorem equal : Lantern.Reference.BeaconStateCopy.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.BeaconStateCopy.equal

theorem publicTrace : Lantern.Reference.BeaconStateCopy.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.BeaconStateCopy.publicTrace

theorem controlTrace : Lantern.Reference.BeaconStateCopy.ControlTrace machine
    Lantern.Proofs.RISCV64.BeaconStateCopy.controlExecution :=
  Lantern.Proofs.RISCV64.BeaconStateCopy.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BeaconStateCopy.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.BeaconStateCopy.nonVacuity

end Lantern.RISCV64.lantern_beacon_state_copy
