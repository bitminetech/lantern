import LanternProofs.ARM64.BoostApplies.Start
import LanternProofs.ARM64.BoostApplies.Vtest
import LanternProofs.ARM64.BoostApplies.Select
import LanternProofs.ARM64.BoostApplies.Present
import LanternProofs.ARM64.BoostApplies.AddWeight
import LanternProofs.ARM64.BoostApplies.NextV
import LanternProofs.ARM64.BoostApplies.ThresholdTest
import LanternProofs.ARM64.BoostApplies.Weak
import LanternProofs.ARM64.BoostApplies.Btest
import LanternProofs.ARM64.BoostApplies.ParentTest
import LanternProofs.ARM64.BoostApplies.TimeTest
import LanternProofs.ARM64.BoostApplies.AuthorTest
import LanternProofs.ARM64.BoostApplies.SlotTest
import LanternProofs.ARM64.BoostApplies.NextB
import LanternProofs.ARM64.BoostApplies.Allow
import LanternProofs.ARM64.BoostApplies.Deny
import LanternProofs.ARM64.BoostApplies.Overflow
import LanternProofs.ARM64.BoostApplies.Invalid
import LanternProofs.BoostApplies.Safety

namespace Lantern.ARM64.BoostApplies

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BoostApplies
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
   blockVtest ha he,
   blockSelect ha he,
   blockPresent ha he,
   blockAddWeight ha he,
   blockNextV ha he,
   blockThresholdTest ha he,
   blockWeak ha he,
   blockBtest ha he,
   blockParentTest ha he,
   blockTimeTest ha he,
   blockAuthorTest ha he,
   blockSlotTest ha he,
   blockNextB ha he,
   blockAllow ha he,
   blockDeny ha he,
   blockOverflow ha he,
   blockInvalid ha he⟩

end Lantern.ARM64.BoostApplies
