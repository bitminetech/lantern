import LanternReference.NodeBlobHeld
import LanternProofs.RISCV64.NodeBlobHeld

noncomputable section

namespace Lantern.RISCV64.lantern_node_blob_held

abbrev machine := Lantern.RISCV64.NodeBlobHeld.machine
abbrev stepBound := Lantern.RISCV64.NodeBlobHeld.stepBound

theorem equal : Lantern.Reference.NodeBlobHeld.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeBlobHeld.equal

theorem publicTrace : Lantern.Reference.NodeBlobHeld.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeBlobHeld.publicTrace

theorem controlTrace : Lantern.Reference.NodeBlobHeld.ControlTrace machine
    Lantern.RISCV64.NodeBlobHeld.controlExecution :=
  Lantern.RISCV64.NodeBlobHeld.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeBlobHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeBlobHeld.nonVacuity

end Lantern.RISCV64.lantern_node_blob_held
