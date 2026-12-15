import LanternReference.ProcessRandaoMixesReset
import LanternProofs.X86_64.ProcessRandaoMixesReset

namespace Lantern.X86_64.lantern_process_randao_mixes_reset

abbrev machine := Lantern.X86_64.ProcessRandaoMixesReset.machine
abbrev stepBound := Lantern.X86_64.ProcessRandaoMixesReset.stepBound

theorem equal : Lantern.Reference.ProcessRandaoMixesReset.spec.Equal .x86_64 stepBound machine :=
  Lantern.X86_64.ProcessRandaoMixesReset.equal

theorem publicTrace : Lantern.Reference.ProcessRandaoMixesReset.spec.PublicTrace machine :=
  Lantern.X86_64.ProcessRandaoMixesReset.publicTrace

theorem controlTrace : Lantern.Reference.ProcessRandaoMixesReset.ControlTrace machine
    Lantern.X86_64.ProcessRandaoMixesReset.controlExecution :=
  Lantern.X86_64.ProcessRandaoMixesReset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessRandaoMixesReset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.X86_64.ProcessRandaoMixesReset.nonVacuity

end Lantern.X86_64.lantern_process_randao_mixes_reset
