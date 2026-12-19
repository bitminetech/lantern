import LanternReference.BeaconStateCopy
import LanternProofs.ARM64.BeaconStateCopy

namespace Lantern.ARM64.lantern_beacon_state_copy

abbrev machine := Lantern.ARM64.BeaconStateCopy.machine
abbrev stepBound := Lantern.ARM64.BeaconStateCopy.stepBound

theorem equal : Lantern.Reference.BeaconStateCopy.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.BeaconStateCopy.equal

theorem publicTrace : Lantern.Reference.BeaconStateCopy.spec.PublicTrace machine :=
  Lantern.ARM64.BeaconStateCopy.publicTrace

theorem controlTrace : Lantern.Reference.BeaconStateCopy.ControlTrace machine
    Lantern.ARM64.BeaconStateCopy.controlExecution :=
  Lantern.ARM64.BeaconStateCopy.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.BeaconStateCopy.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.BeaconStateCopy.nonVacuity

end Lantern.ARM64.lantern_beacon_state_copy
