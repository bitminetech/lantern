import LanternReference.NodeReconCount
import LanternProofs.ARM64.NodeReconCount

namespace Lantern.ARM64.lantern_node_recon_count

abbrev machine := Lantern.ARM64.NodeReconCount.machine
abbrev stepBound := Lantern.ARM64.NodeReconCount.stepBound

theorem equal : Lantern.Reference.NodeReconCount.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.NodeReconCount.equal

theorem publicTrace : Lantern.Reference.NodeReconCount.spec.PublicTrace machine :=
  Lantern.ARM64.NodeReconCount.publicTrace

theorem controlTrace : Lantern.Reference.NodeReconCount.ControlTrace machine
    Lantern.ARM64.NodeReconCount.controlExecution :=
  Lantern.ARM64.NodeReconCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeReconCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.NodeReconCount.nonVacuity

end Lantern.ARM64.lantern_node_recon_count
