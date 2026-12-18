import LanternReference.StoreJustifiedCheckpointState
import LanternProofs.ARM64.StoreJustifiedCheckpointState

namespace Lantern.ARM64.lantern_store_justified_checkpoint_state

abbrev machine := Lantern.ARM64.StoreJustifiedCheckpointState.machine
abbrev stepBound := Lantern.ARM64.StoreJustifiedCheckpointState.stepBound

theorem equal : Lantern.Reference.StoreJustifiedCheckpointState.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.StoreJustifiedCheckpointState.equal

theorem publicTrace : Lantern.Reference.StoreJustifiedCheckpointState.spec.PublicTrace machine :=
  Lantern.ARM64.StoreJustifiedCheckpointState.publicTrace

theorem controlTrace : Lantern.Reference.StoreJustifiedCheckpointState.ControlTrace machine
    Lantern.ARM64.StoreJustifiedCheckpointState.controlExecution :=
  Lantern.ARM64.StoreJustifiedCheckpointState.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StoreJustifiedCheckpointState.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.StoreJustifiedCheckpointState.nonVacuity

end Lantern.ARM64.lantern_store_justified_checkpoint_state
