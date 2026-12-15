import LanternReference.ProcessRandaoMixesReset
import LanternProofs.ARM64.ProcessRandaoMixesReset

namespace Lantern.ARM64.lantern_process_randao_mixes_reset

abbrev machine := Lantern.ARM64.ProcessRandaoMixesReset.machine
abbrev stepBound := Lantern.ARM64.ProcessRandaoMixesReset.stepBound

theorem equal : Lantern.Reference.ProcessRandaoMixesReset.spec.Equal .arm64 stepBound machine :=
  Lantern.ARM64.ProcessRandaoMixesReset.equal

theorem publicTrace : Lantern.Reference.ProcessRandaoMixesReset.spec.PublicTrace machine :=
  Lantern.ARM64.ProcessRandaoMixesReset.publicTrace

theorem controlTrace : Lantern.Reference.ProcessRandaoMixesReset.ControlTrace machine
    Lantern.ARM64.ProcessRandaoMixesReset.controlExecution :=
  Lantern.ARM64.ProcessRandaoMixesReset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessRandaoMixesReset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.ARM64.ProcessRandaoMixesReset.nonVacuity

end Lantern.ARM64.lantern_process_randao_mixes_reset
