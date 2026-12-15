import LanternReference.NodeBlobsHeld
import LanternProofs.X86_64.NodeBlobsHeld

namespace Lantern.X86_64.lantern_node_blobs_held

abbrev machine := Lantern.X86_64.NodeBlobsHeld.machine
abbrev stepBound := Lantern.X86_64.NodeBlobsHeld.stepBound

theorem equal : Lantern.Reference.NodeBlobsHeld.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeBlobsHeld.equal

theorem publicTrace : Lantern.Reference.NodeBlobsHeld.spec.PublicTrace machine :=
  Lantern.X86_64.NodeBlobsHeld.publicTrace

theorem controlTrace : Lantern.Reference.NodeBlobsHeld.ControlTrace machine
    Lantern.X86_64.NodeBlobsHeld.controlExecution :=
  Lantern.X86_64.NodeBlobsHeld.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeBlobsHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeBlobsHeld.nonVacuity

end Lantern.X86_64.lantern_node_blobs_held
