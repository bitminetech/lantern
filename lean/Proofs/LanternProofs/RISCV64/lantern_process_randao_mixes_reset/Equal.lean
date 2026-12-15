import LanternReference.ProcessRandaoMixesReset
import LanternProofs.RISCV64.ProcessRandaoMixesReset

noncomputable section

namespace Lantern.RISCV64.lantern_process_randao_mixes_reset

abbrev machine := Lantern.RISCV64.ProcessRandaoMixesReset.machine
abbrev stepBound := Lantern.RISCV64.ProcessRandaoMixesReset.stepBound

theorem equal : Lantern.Reference.ProcessRandaoMixesReset.spec.Equal .riscv64 stepBound machine :=
  Lantern.RISCV64.ProcessRandaoMixesReset.equal

theorem publicTrace : Lantern.Reference.ProcessRandaoMixesReset.spec.PublicTrace machine :=
  Lantern.RISCV64.ProcessRandaoMixesReset.publicTrace

theorem controlTrace : Lantern.Reference.ProcessRandaoMixesReset.ControlTrace machine
    Lantern.RISCV64.ProcessRandaoMixesReset.controlExecution :=
  Lantern.RISCV64.ProcessRandaoMixesReset.controlTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessRandaoMixesReset.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.RISCV64.ProcessRandaoMixesReset.nonVacuity

end Lantern.RISCV64.lantern_process_randao_mixes_reset
