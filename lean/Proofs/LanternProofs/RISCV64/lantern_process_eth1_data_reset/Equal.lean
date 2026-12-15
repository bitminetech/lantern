import LanternReference.ProcessEth1DataReset
import LanternProofs.RISCV64.ProcessEth1DataReset

noncomputable section

namespace Lantern.RISCV64.lantern_process_eth1_data_reset

abbrev machine := Lantern.RISCV64.ProcessEth1DataReset.machine
abbrev stepBound := Lantern.RISCV64.ProcessEth1DataReset.stepBound

theorem equal : Lantern.Reference.ProcessEth1DataReset.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.ProcessEth1DataReset.equal

theorem publicTrace : Lantern.Reference.ProcessEth1DataReset.spec.PublicTrace machine :=
  Lantern.RISCV64.ProcessEth1DataReset.publicTrace

theorem controlTrace : Lantern.Reference.ProcessEth1DataReset.ControlTrace machine
    Lantern.RISCV64.ProcessEth1DataReset.controlExecution :=
  Lantern.RISCV64.ProcessEth1DataReset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessEth1DataReset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.ProcessEth1DataReset.nonVacuity

end Lantern.RISCV64.lantern_process_eth1_data_reset
