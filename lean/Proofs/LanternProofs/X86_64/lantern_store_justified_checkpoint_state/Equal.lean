import LanternReference.StoreJustifiedCheckpointState
import LanternProofs.X86_64.StoreJustifiedCheckpointState

namespace Lantern.X86_64.lantern_store_justified_checkpoint_state

abbrev machine := Lantern.X86_64.StoreJustifiedCheckpointState.machine
abbrev stepBound := Lantern.X86_64.StoreJustifiedCheckpointState.stepBound

theorem equal : Lantern.Reference.StoreJustifiedCheckpointState.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.StoreJustifiedCheckpointState.equal

theorem publicTrace : Lantern.Reference.StoreJustifiedCheckpointState.spec.PublicTrace machine :=
  Lantern.X86_64.StoreJustifiedCheckpointState.publicTrace

theorem controlTrace : Lantern.Reference.StoreJustifiedCheckpointState.ControlTrace machine
    Lantern.X86_64.StoreJustifiedCheckpointState.controlExecution :=
  Lantern.X86_64.StoreJustifiedCheckpointState.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StoreJustifiedCheckpointState.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.StoreJustifiedCheckpointState.nonVacuity

end Lantern.X86_64.lantern_store_justified_checkpoint_state
