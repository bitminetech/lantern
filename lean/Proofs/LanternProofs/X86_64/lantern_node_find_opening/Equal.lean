import LanternReference.NodeFindOpening
import LanternProofs.X86_64.NodeFindOpening

namespace Lantern.X86_64.lantern_node_find_opening

abbrev machine := Lantern.X86_64.NodeFindOpening.machine
abbrev stepBound := Lantern.X86_64.NodeFindOpening.stepBound

theorem equal : Lantern.Reference.NodeFindOpening.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeFindOpening.equal

theorem publicTrace : Lantern.Reference.NodeFindOpening.spec.PublicTrace machine :=
  Lantern.X86_64.NodeFindOpening.publicTrace

theorem controlTrace : Lantern.Reference.NodeFindOpening.ControlTrace machine
    Lantern.X86_64.NodeFindOpening.controlExecution :=
  Lantern.X86_64.NodeFindOpening.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeFindOpening.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeFindOpening.nonVacuity

end Lantern.X86_64.lantern_node_find_opening
