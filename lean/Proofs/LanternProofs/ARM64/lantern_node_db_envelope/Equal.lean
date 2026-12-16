import LanternReference.NodeDbEnvelope
import LanternProofs.ARM64.NodeDbEnvelope.Equal

namespace Lantern.ARM64.lantern_node_db_envelope

abbrev machine := Lantern.ARM64.NodeDbEnvelope.machine
abbrev stepBound := Lantern.ARM64.NodeDbEnvelope.stepBound

theorem equal : Lantern.Reference.NodeDbEnvelope.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeDbEnvelope.equal

theorem publicTrace : Lantern.Reference.NodeDbEnvelope.spec.PublicTrace machine :=
  Lantern.ARM64.NodeDbEnvelope.publicTrace

theorem controlTrace : Lantern.Reference.NodeDbEnvelope.ControlTrace machine
    Lantern.ARM64.NodeDbEnvelope.controlExecution :=
  Lantern.ARM64.NodeDbEnvelope.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeDbEnvelope.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeDbEnvelope.nonVacuity

end Lantern.ARM64.lantern_node_db_envelope
