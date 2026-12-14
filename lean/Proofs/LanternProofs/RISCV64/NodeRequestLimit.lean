import LanternProofs.RISCV64.NodeRequestLimit.Equal

noncomputable section

namespace Lantern.RISCV64.NodeRequestLimit

abbrev machine := Lantern.Proofs.RISCV64.NodeRequestLimit.machine
abbrev stepBound := Lantern.Proofs.RISCV64.NodeRequestLimit.stepBound
abbrev ControlTrace := Lantern.Proofs.RISCV64.NodeRequestLimit.ControlTrace

export Lantern.Proofs.RISCV64.NodeRequestLimit (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.NodeRequestLimit
