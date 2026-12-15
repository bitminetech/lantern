import LanternReference.NodeBlobsHeld
import LanternProofs.ARM64.NodeBlobsHeld

namespace Lantern.ARM64.lantern_node_blobs_held

abbrev machine := Lantern.ARM64.NodeBlobsHeld.machine
abbrev stepBound := Lantern.ARM64.NodeBlobsHeld.stepBound

theorem equal : Lantern.Reference.NodeBlobsHeld.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeBlobsHeld.equal

theorem publicTrace : Lantern.Reference.NodeBlobsHeld.spec.PublicTrace machine :=
  Lantern.ARM64.NodeBlobsHeld.publicTrace

theorem controlTrace : Lantern.Reference.NodeBlobsHeld.ControlTrace machine
    Lantern.ARM64.NodeBlobsHeld.controlExecution :=
  Lantern.ARM64.NodeBlobsHeld.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeBlobsHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeBlobsHeld.nonVacuity

end Lantern.ARM64.lantern_node_blobs_held
