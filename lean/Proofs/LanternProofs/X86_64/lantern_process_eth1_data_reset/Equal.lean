import LanternReference.ProcessEth1DataReset
import LanternProofs.X86_64.ProcessEth1DataReset

namespace Lantern.X86_64.lantern_process_eth1_data_reset

abbrev machine := Lantern.X86_64.ProcessEth1DataReset.machine
abbrev stepBound := Lantern.X86_64.ProcessEth1DataReset.stepBound

theorem equal : Lantern.Reference.ProcessEth1DataReset.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.ProcessEth1DataReset.equal

theorem publicTrace : Lantern.Reference.ProcessEth1DataReset.spec.PublicTrace machine :=
  Lantern.X86_64.ProcessEth1DataReset.publicTrace

theorem controlTrace : Lantern.Reference.ProcessEth1DataReset.ControlTrace machine
    Lantern.X86_64.ProcessEth1DataReset.controlExecution :=
  Lantern.X86_64.ProcessEth1DataReset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessEth1DataReset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.ProcessEth1DataReset.nonVacuity

end Lantern.X86_64.lantern_process_eth1_data_reset
