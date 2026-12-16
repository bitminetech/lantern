import LanternReference.NodeBlobHeld
import LanternProofs.ARM64.NodeBlobHeld

namespace Lantern.ARM64.lantern_node_blob_held

abbrev machine := Lantern.ARM64.NodeBlobHeld.machine
abbrev stepBound := Lantern.ARM64.NodeBlobHeld.stepBound

theorem equal : Lantern.Reference.NodeBlobHeld.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeBlobHeld.equal

theorem publicTrace : Lantern.Reference.NodeBlobHeld.spec.PublicTrace machine :=
  Lantern.ARM64.NodeBlobHeld.publicTrace

theorem controlTrace : Lantern.Reference.NodeBlobHeld.ControlTrace machine
    Lantern.ARM64.NodeBlobHeld.controlExecution :=
  Lantern.ARM64.NodeBlobHeld.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeBlobHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeBlobHeld.nonVacuity

end Lantern.ARM64.lantern_node_blob_held
