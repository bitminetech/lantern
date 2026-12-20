import LanternProofs.X86_64.AttestationScore.Start
import LanternProofs.X86_64.AttestationScore.InitRows
import LanternProofs.X86_64.AttestationScore.InitSum
import LanternProofs.X86_64.AttestationScore.Vtest
import LanternProofs.X86_64.AttestationScore.Select
import LanternProofs.X86_64.AttestationScore.LatestTest
import LanternProofs.X86_64.AttestationScore.ModeTest
import LanternProofs.X86_64.AttestationScore.ParentTest
import LanternProofs.X86_64.AttestationScore.ParentStatus
import LanternProofs.X86_64.AttestationScore.SlotTest
import LanternProofs.X86_64.AttestationScore.BitTest
import LanternProofs.X86_64.AttestationScore.FullTest
import LanternProofs.X86_64.AttestationScore.SetFull
import LanternProofs.X86_64.AttestationScore.SetEmpty
import LanternProofs.X86_64.AttestationScore.SetPending
import LanternProofs.X86_64.AttestationScore.WalkTest
import LanternProofs.X86_64.AttestationScore.StepUp
import LanternProofs.X86_64.AttestationScore.Follow
import LanternProofs.X86_64.AttestationScore.SameRoot
import LanternProofs.X86_64.AttestationScore.PendingTest
import LanternProofs.X86_64.AttestationScore.MatchStatus
import LanternProofs.X86_64.AttestationScore.AddWeight
import LanternProofs.X86_64.AttestationScore.Carry
import LanternProofs.X86_64.AttestationScore.NextV
import LanternProofs.X86_64.AttestationScore.FinalTest
import LanternProofs.X86_64.AttestationScore.Publish
import LanternProofs.X86_64.AttestationScore.Overflow
import LanternProofs.X86_64.AttestationScore.Unknown
import LanternProofs.AttestationScore.Safety

namespace Lantern.X86_64.AttestationScore

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AttestationScore Lantern.Contract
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
   blockInitRows ha he,
   blockInitSum ha he,
   blockVtest ha he,
   blockSelect ha he,
   blockLatestTest ha he,
   blockModeTest ha he,
   blockParentTest ha he,
   blockParentStatus ha he,
   blockSlotTest ha he,
   blockBitTest ha he,
   blockFullTest ha he,
   blockSetFull ha he,
   blockSetEmpty ha he,
   blockSetPending ha he,
   blockWalkTest ha he,
   blockStepUp ha he,
   blockFollow ha he,
   blockSameRoot ha he,
   blockPendingTest ha he,
   blockMatchStatus ha he,
   blockAddWeight ha he,
   blockCarry ha he,
   blockNextV ha he,
   blockFinalTest ha he,
   blockPublish ha he,
   blockOverflow ha he,
   blockUnknown ha he⟩

end Lantern.X86_64.AttestationScore
