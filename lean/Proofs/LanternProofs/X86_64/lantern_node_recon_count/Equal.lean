import LanternReference.NodeReconCount
import LanternProofs.X86_64.NodeReconCount

namespace Lantern.X86_64.lantern_node_recon_count

abbrev machine := Lantern.X86_64.NodeReconCount.machine
abbrev stepBound := Lantern.X86_64.NodeReconCount.stepBound

theorem equal : Lantern.Reference.NodeReconCount.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.NodeReconCount.equal

theorem publicTrace : Lantern.Reference.NodeReconCount.spec.PublicTrace machine :=
  Lantern.X86_64.NodeReconCount.publicTrace

theorem controlTrace : Lantern.Reference.NodeReconCount.ControlTrace machine
    Lantern.X86_64.NodeReconCount.controlExecution :=
  Lantern.X86_64.NodeReconCount.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeReconCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.NodeReconCount.nonVacuity

end Lantern.X86_64.lantern_node_recon_count
