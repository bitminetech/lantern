import LanternReference.StoreJustifiedCheckpointState
import LanternProofs.RISCV64.StoreJustifiedCheckpointState

noncomputable section

namespace Lantern.RISCV64.lantern_store_justified_checkpoint_state

abbrev machine := Lantern.RISCV64.StoreJustifiedCheckpointState.machine
abbrev stepBound := Lantern.RISCV64.StoreJustifiedCheckpointState.stepBound

theorem equal : Lantern.Reference.StoreJustifiedCheckpointState.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.StoreJustifiedCheckpointState.equal

theorem publicTrace : Lantern.Reference.StoreJustifiedCheckpointState.spec.PublicTrace machine :=
  Lantern.RISCV64.StoreJustifiedCheckpointState.publicTrace

theorem controlTrace : Lantern.Reference.StoreJustifiedCheckpointState.ControlTrace machine
    Lantern.RISCV64.StoreJustifiedCheckpointState.controlExecution :=
  Lantern.RISCV64.StoreJustifiedCheckpointState.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StoreJustifiedCheckpointState.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.StoreJustifiedCheckpointState.nonVacuity

end Lantern.RISCV64.lantern_store_justified_checkpoint_state
