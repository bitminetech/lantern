import LanternReference.NodeReconCount
import LanternProofs.RISCV64.NodeReconCount

noncomputable section

namespace Lantern.RISCV64.lantern_node_recon_count

abbrev machine := Lantern.RISCV64.NodeReconCount.machine
abbrev stepBound := Lantern.RISCV64.NodeReconCount.stepBound

theorem equal : Lantern.Reference.NodeReconCount.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.NodeReconCount.equal

theorem publicTrace : Lantern.Reference.NodeReconCount.spec.PublicTrace machine :=
  Lantern.RISCV64.NodeReconCount.publicTrace

theorem controlTrace : Lantern.Reference.NodeReconCount.ControlTrace machine
    Lantern.RISCV64.NodeReconCount.controlExecution :=
  Lantern.RISCV64.NodeReconCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeReconCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.NodeReconCount.nonVacuity

end Lantern.RISCV64.lantern_node_recon_count
