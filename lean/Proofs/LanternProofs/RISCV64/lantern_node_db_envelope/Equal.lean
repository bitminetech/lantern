import LanternReference.NodeDbEnvelope
import LanternProofs.RISCV64.NodeDbEnvelope.Equal

noncomputable section

namespace Lantern.RISCV64.lantern_node_db_envelope

abbrev machine := Lantern.RISCV64.NodeDbEnvelope.machine
abbrev stepBound := Lantern.RISCV64.NodeDbEnvelope.stepBound

theorem equal : Lantern.Reference.NodeDbEnvelope.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeDbEnvelope.equal

theorem publicTrace : Lantern.Reference.NodeDbEnvelope.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeDbEnvelope.publicTrace

theorem controlTrace : Lantern.Reference.NodeDbEnvelope.ControlTrace machine
    Lantern.RISCV64.NodeDbEnvelope.controlExecution :=
  Lantern.RISCV64.NodeDbEnvelope.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeDbEnvelope.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeDbEnvelope.nonVacuity

end Lantern.RISCV64.lantern_node_db_envelope
