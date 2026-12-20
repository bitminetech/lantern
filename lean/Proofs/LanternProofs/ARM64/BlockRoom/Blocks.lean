import LanternProofs.ARM64.BlockRoom.Start
import LanternProofs.ARM64.BlockRoom.Vote
import LanternProofs.ARM64.BlockRoom.Legacy
import LanternProofs.ARM64.BlockRoom.Registry
import LanternProofs.ARM64.BlockRoom.Balances
import LanternProofs.ARM64.BlockRoom.Phase
import LanternProofs.ARM64.BlockRoom.PreviousFlags
import LanternProofs.ARM64.BlockRoom.CurrentFlags
import LanternProofs.ARM64.BlockRoom.Inactivity
import LanternProofs.ARM64.BlockRoom.Execution
import LanternProofs.ARM64.BlockRoom.Deposits
import LanternProofs.ARM64.BlockRoom.Withdrawals
import LanternProofs.ARM64.BlockRoom.Consolidations
import LanternProofs.ARM64.BlockRoom.Builders
import LanternProofs.ARM64.BlockRoom.BuilderRows
import LanternProofs.ARM64.BlockRoom.Payments
import LanternProofs.ARM64.BlockRoom.Bid
import LanternProofs.ARM64.BlockRoom.Payload
import LanternProofs.ARM64.BlockRoom.Finish
import LanternProofs.ARM64.BlockRoom.AttStart
import LanternProofs.ARM64.BlockRoom.OldTest
import LanternProofs.ARM64.BlockRoom.OldItem
import LanternProofs.ARM64.BlockRoom.OldEnough
import LanternProofs.ARM64.BlockRoom.CurStart
import LanternProofs.ARM64.BlockRoom.NewTest
import LanternProofs.ARM64.BlockRoom.NewItem
import LanternProofs.ARM64.BlockRoom.NewEnough
import LanternProofs.ARM64.BlockRoom.Succeed
import LanternProofs.ARM64.BlockRoom.Failed
import LanternProofs.BlockRoom.Safety

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .arm64 (backend e m a) :=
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

end Lantern.ARM64.BlockRoom
