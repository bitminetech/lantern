import LanternProofs.ARM64.AttestationScore.Start
import LanternProofs.ARM64.AttestationScore.InitRows
import LanternProofs.ARM64.AttestationScore.InitSum
import LanternProofs.ARM64.AttestationScore.Vtest
import LanternProofs.ARM64.AttestationScore.Select
import LanternProofs.ARM64.AttestationScore.LatestTest
import LanternProofs.ARM64.AttestationScore.ModeTest
import LanternProofs.ARM64.AttestationScore.ParentTest
import LanternProofs.ARM64.AttestationScore.ParentStatus
import LanternProofs.ARM64.AttestationScore.SlotTest
import LanternProofs.ARM64.AttestationScore.BitTest
import LanternProofs.ARM64.AttestationScore.FullTest
import LanternProofs.ARM64.AttestationScore.SetFull
import LanternProofs.ARM64.AttestationScore.SetEmpty
import LanternProofs.ARM64.AttestationScore.SetPending
import LanternProofs.ARM64.AttestationScore.WalkTest
import LanternProofs.ARM64.AttestationScore.StepUp
import LanternProofs.ARM64.AttestationScore.Follow
import LanternProofs.ARM64.AttestationScore.SameRoot
import LanternProofs.ARM64.AttestationScore.PendingTest
import LanternProofs.ARM64.AttestationScore.MatchStatus
import LanternProofs.ARM64.AttestationScore.AddWeight
import LanternProofs.ARM64.AttestationScore.Carry
import LanternProofs.ARM64.AttestationScore.NextV
import LanternProofs.ARM64.AttestationScore.FinalTest
import LanternProofs.ARM64.AttestationScore.Publish
import LanternProofs.ARM64.AttestationScore.Overflow
import LanternProofs.ARM64.AttestationScore.Unknown
import LanternProofs.AttestationScore.Safety

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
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

end Lantern.ARM64.AttestationScore
