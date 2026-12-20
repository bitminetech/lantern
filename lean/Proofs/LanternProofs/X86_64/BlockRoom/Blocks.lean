import LanternProofs.X86_64.BlockRoom.Start
import LanternProofs.X86_64.BlockRoom.Vote
import LanternProofs.X86_64.BlockRoom.Legacy
import LanternProofs.X86_64.BlockRoom.Registry
import LanternProofs.X86_64.BlockRoom.Balances
import LanternProofs.X86_64.BlockRoom.Phase
import LanternProofs.X86_64.BlockRoom.PreviousFlags
import LanternProofs.X86_64.BlockRoom.CurrentFlags
import LanternProofs.X86_64.BlockRoom.Inactivity
import LanternProofs.X86_64.BlockRoom.Execution
import LanternProofs.X86_64.BlockRoom.Deposits
import LanternProofs.X86_64.BlockRoom.Withdrawals
import LanternProofs.X86_64.BlockRoom.Consolidations
import LanternProofs.X86_64.BlockRoom.Builders
import LanternProofs.X86_64.BlockRoom.BuilderRows
import LanternProofs.X86_64.BlockRoom.Payments
import LanternProofs.X86_64.BlockRoom.Bid
import LanternProofs.X86_64.BlockRoom.Payload
import LanternProofs.X86_64.BlockRoom.Finish
import LanternProofs.X86_64.BlockRoom.AttStart
import LanternProofs.X86_64.BlockRoom.OldTest
import LanternProofs.X86_64.BlockRoom.OldItem
import LanternProofs.X86_64.BlockRoom.OldEnough
import LanternProofs.X86_64.BlockRoom.CurStart
import LanternProofs.X86_64.BlockRoom.NewTest
import LanternProofs.X86_64.BlockRoom.NewItem
import LanternProofs.X86_64.BlockRoom.NewEnough
import LanternProofs.X86_64.BlockRoom.Succeed
import LanternProofs.X86_64.BlockRoom.Failed
import LanternProofs.BlockRoom.Safety

namespace Lantern.X86_64.BlockRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .x86_64 (backend e m a) :=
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

end Lantern.X86_64.BlockRoom
