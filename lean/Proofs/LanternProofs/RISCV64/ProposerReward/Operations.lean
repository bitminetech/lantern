import LanternProofs.RISCV64.ProposerReward.Save
import LanternProofs.RISCV64.ProposerReward.Call
import LanternProofs.RISCV64.ProposerReward.Arithmetic
import LanternProofs.RISCV64.ProposerReward.Load
import LanternProofs.RISCV64.ProposerReward.Branches

namespace Lantern.Proofs.RISCV64.ProposerReward

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetProposerReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

end Lantern.Proofs.RISCV64.ProposerReward
