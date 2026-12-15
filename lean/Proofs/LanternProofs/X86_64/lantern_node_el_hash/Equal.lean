import LanternReference.NodeElHash
import LanternProofs.X86_64.NodeElHash

namespace Lantern.X86_64.lantern_node_el_hash

abbrev machine := Lantern.X86_64.NodeElHash.machine
abbrev stepBound := Lantern.X86_64.NodeElHash.stepBound

theorem equal : Lantern.Reference.NodeElHash.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeElHash.equal

theorem publicTrace : Lantern.Reference.NodeElHash.spec.PublicTrace machine :=
  Lantern.X86_64.NodeElHash.publicTrace

theorem controlTrace : Lantern.Reference.NodeElHash.ControlTrace machine
    Lantern.X86_64.NodeElHash.controlExecution :=
  Lantern.X86_64.NodeElHash.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeElHash.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeElHash.nonVacuity

end Lantern.X86_64.lantern_node_el_hash
