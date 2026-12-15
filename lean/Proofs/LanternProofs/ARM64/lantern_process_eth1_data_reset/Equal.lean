import LanternReference.ProcessEth1DataReset
import LanternProofs.ARM64.ProcessEth1DataReset

namespace Lantern.ARM64.lantern_process_eth1_data_reset

abbrev machine := Lantern.ARM64.ProcessEth1DataReset.machine
abbrev stepBound := Lantern.ARM64.ProcessEth1DataReset.stepBound

theorem equal : Lantern.Reference.ProcessEth1DataReset.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.ProcessEth1DataReset.equal

theorem publicTrace : Lantern.Reference.ProcessEth1DataReset.spec.PublicTrace machine :=
  Lantern.ARM64.ProcessEth1DataReset.publicTrace

theorem controlTrace : Lantern.Reference.ProcessEth1DataReset.ControlTrace machine
    Lantern.ARM64.ProcessEth1DataReset.controlExecution :=
  Lantern.ARM64.ProcessEth1DataReset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessEth1DataReset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.ProcessEth1DataReset.nonVacuity

end Lantern.ARM64.lantern_process_eth1_data_reset
