import LanternReference.NodeBlobHeld
import LanternProofs.X86_64.NodeBlobHeld

namespace Lantern.X86_64.lantern_node_blob_held

abbrev machine := Lantern.X86_64.NodeBlobHeld.machine
abbrev stepBound := Lantern.X86_64.NodeBlobHeld.stepBound

theorem equal : Lantern.Reference.NodeBlobHeld.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeBlobHeld.equal

theorem publicTrace : Lantern.Reference.NodeBlobHeld.spec.PublicTrace machine :=
  Lantern.X86_64.NodeBlobHeld.publicTrace

theorem controlTrace : Lantern.Reference.NodeBlobHeld.ControlTrace machine
    Lantern.X86_64.NodeBlobHeld.controlExecution :=
  Lantern.X86_64.NodeBlobHeld.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeBlobHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeBlobHeld.nonVacuity

end Lantern.X86_64.lantern_node_blob_held
