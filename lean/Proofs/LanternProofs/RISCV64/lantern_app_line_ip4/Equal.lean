import LanternReference.AppLineIp4
import LanternProofs.RISCV64.AppLineIp4.Equal

noncomputable section

namespace Lantern.RISCV64.lantern_app_line_ip4

abbrev machine := Lantern.Proofs.RISCV64.AppLineIp4.machine
abbrev stepBound := Lantern.Proofs.RISCV64.AppLineIp4.stepBound

theorem equal : Lantern.Reference.AppLineIp4.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.AppLineIp4.equal

theorem publicTrace : Lantern.Reference.AppLineIp4.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.AppLineIp4.publicTrace

theorem controlTrace : Lantern.Reference.AppLineIp4.ControlTrace machine
    Lantern.Proofs.RISCV64.AppLineIp4.controlExecution :=
  Lantern.Proofs.RISCV64.AppLineIp4.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppLineIp4.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.AppLineIp4.nonVacuity

end Lantern.RISCV64.lantern_app_line_ip4
