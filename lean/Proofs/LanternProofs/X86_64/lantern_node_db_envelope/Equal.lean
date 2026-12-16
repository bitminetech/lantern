import LanternReference.NodeDbEnvelope
import LanternProofs.X86_64.NodeDbEnvelope.Equal

namespace Lantern.X86_64.lantern_node_db_envelope

abbrev machine := Lantern.X86_64.NodeDbEnvelope.machine
abbrev stepBound := Lantern.X86_64.NodeDbEnvelope.stepBound

theorem equal : Lantern.Reference.NodeDbEnvelope.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeDbEnvelope.equal

theorem publicTrace : Lantern.Reference.NodeDbEnvelope.spec.PublicTrace machine :=
  Lantern.X86_64.NodeDbEnvelope.publicTrace

theorem controlTrace : Lantern.Reference.NodeDbEnvelope.ControlTrace machine
    Lantern.X86_64.NodeDbEnvelope.controlExecution :=
  Lantern.X86_64.NodeDbEnvelope.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeDbEnvelope.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeDbEnvelope.nonVacuity

end Lantern.X86_64.lantern_node_db_envelope
