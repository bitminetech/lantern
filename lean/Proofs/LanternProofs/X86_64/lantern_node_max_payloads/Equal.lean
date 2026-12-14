import LanternProofs.X86_64.NodeRequestLimit
import LanternReference.NodeMaxPayloads

namespace Lantern.X86_64.lantern_node_max_payloads

abbrev machine := NodeRequestLimit.machine .payloads
abbrev stepBound := NodeRequestLimit.stepBound

theorem equal : Lantern.Reference.NodeMaxPayloads.spec.Equal .x86_64 stepBound machine :=
  NodeRequestLimit.equal .payloads

theorem publicTrace : Lantern.Reference.NodeMaxPayloads.spec.PublicTrace machine :=
  NodeRequestLimit.publicTrace .payloads

theorem controlTrace : NodeRequestLimit.ControlTrace .payloads :=
  NodeRequestLimit.controlTrace .payloads

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeMaxPayloads.spec.entry m a ∧ machine.admissible e m a :=
  NodeRequestLimit.nonVacuity .payloads

end Lantern.X86_64.lantern_node_max_payloads
