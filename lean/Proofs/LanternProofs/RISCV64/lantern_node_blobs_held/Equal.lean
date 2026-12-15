import LanternReference.NodeBlobsHeld
import LanternProofs.RISCV64.NodeBlobsHeld

noncomputable section

namespace Lantern.RISCV64.lantern_node_blobs_held

abbrev machine := Lantern.RISCV64.NodeBlobsHeld.machine
abbrev stepBound := Lantern.RISCV64.NodeBlobsHeld.stepBound

theorem equal : Lantern.Reference.NodeBlobsHeld.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeBlobsHeld.equal

theorem publicTrace : Lantern.Reference.NodeBlobsHeld.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeBlobsHeld.publicTrace

theorem controlTrace : Lantern.Reference.NodeBlobsHeld.ControlTrace machine
    Lantern.RISCV64.NodeBlobsHeld.controlExecution :=
  Lantern.RISCV64.NodeBlobsHeld.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeBlobsHeld.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeBlobsHeld.nonVacuity

end Lantern.RISCV64.lantern_node_blobs_held
