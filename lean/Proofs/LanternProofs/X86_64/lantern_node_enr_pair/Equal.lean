import LanternReference.NodeEnrPair
import LanternProofs.X86_64.NodeEnrPair

namespace Lantern.X86_64.lantern_node_enr_pair

abbrev machine := Lantern.X86_64.NodeEnrPair.machine
abbrev stepBound := Lantern.X86_64.NodeEnrPair.stepBound

theorem equal : Lantern.Reference.NodeEnrPair.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeEnrPair.equal

theorem publicTrace : Lantern.Reference.NodeEnrPair.spec.PublicTrace machine :=
  Lantern.X86_64.NodeEnrPair.publicTrace

theorem controlTrace : Lantern.Reference.NodeEnrPair.ControlTrace machine
    Lantern.X86_64.NodeEnrPair.controlExecution :=
  Lantern.X86_64.NodeEnrPair.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeEnrPair.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeEnrPair.nonVacuity

end Lantern.X86_64.lantern_node_enr_pair
