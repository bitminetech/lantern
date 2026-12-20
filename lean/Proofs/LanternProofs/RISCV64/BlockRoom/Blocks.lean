import LanternProofs.RISCV64.BlockRoom.Start
import LanternProofs.RISCV64.BlockRoom.Vote
import LanternProofs.RISCV64.BlockRoom.Legacy
import LanternProofs.RISCV64.BlockRoom.Registry
import LanternProofs.RISCV64.BlockRoom.Balances
import LanternProofs.RISCV64.BlockRoom.Phase
import LanternProofs.RISCV64.BlockRoom.PreviousFlags
import LanternProofs.RISCV64.BlockRoom.CurrentFlags
import LanternProofs.RISCV64.BlockRoom.Inactivity
import LanternProofs.RISCV64.BlockRoom.Execution
import LanternProofs.RISCV64.BlockRoom.Deposits
import LanternProofs.RISCV64.BlockRoom.Withdrawals
import LanternProofs.RISCV64.BlockRoom.Consolidations
import LanternProofs.RISCV64.BlockRoom.Builders
import LanternProofs.RISCV64.BlockRoom.BuilderRows
import LanternProofs.RISCV64.BlockRoom.Payments
import LanternProofs.RISCV64.BlockRoom.Bid
import LanternProofs.RISCV64.BlockRoom.Payload
import LanternProofs.RISCV64.BlockRoom.Finish
import LanternProofs.RISCV64.BlockRoom.AttStart
import LanternProofs.RISCV64.BlockRoom.OldTest
import LanternProofs.RISCV64.BlockRoom.OldItem
import LanternProofs.RISCV64.BlockRoom.OldEnough
import LanternProofs.RISCV64.BlockRoom.CurStart
import LanternProofs.RISCV64.BlockRoom.NewTest
import LanternProofs.RISCV64.BlockRoom.NewItem
import LanternProofs.RISCV64.BlockRoom.NewEnough
import LanternProofs.RISCV64.BlockRoom.Succeed
import LanternProofs.RISCV64.BlockRoom.Failed
import LanternProofs.BlockRoom.Safety

namespace Lantern.Proofs.RISCV64.BlockRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .riscv64 (backend e m a) :=
  ⟨blockStart ha he,
   blockVote ha he,
   blockLegacy ha he,
   blockRegistry ha he,
   blockBalances ha he,
   blockPhase ha he,
   blockPreviousFlags ha he,
   blockCurrentFlags ha he,
   blockInactivity ha he,
   blockExecution ha he,
   blockDeposits ha he,
   blockWithdrawals ha he,
   blockConsolidations ha he,
   blockBuilders ha he,
   blockBuilderRows ha he,
   blockPayments ha he,
   blockBid ha he,
   blockPayload ha he,
   blockFinish ha he,
   blockAttStart ha he,
   blockOldTest ha he,
   blockOldItem ha he,
   blockOldEnough ha he,
   blockCurStart ha he,
   blockNewTest ha he,
   blockNewItem ha he,
   blockNewEnough ha he,
   blockSucceed ha he,
   blockFailed ha he⟩

end Lantern.Proofs.RISCV64.BlockRoom
