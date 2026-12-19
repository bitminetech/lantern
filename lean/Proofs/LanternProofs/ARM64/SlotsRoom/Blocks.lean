import LanternProofs.ARM64.SlotsRoom.Init
import LanternProofs.ARM64.SlotsRoom.Epochs
import LanternProofs.ARM64.SlotsRoom.Batches
import LanternProofs.ARM64.SlotsRoom.Field
import LanternProofs.ARM64.SlotsRoom.Limit
import LanternProofs.ARM64.SlotsRoom.EndOfPart
import LanternProofs.ARM64.SlotsRoom.Used
import LanternProofs.ARM64.SlotsRoom.Growth
import LanternProofs.ARM64.SlotsRoom.Turn
import LanternProofs.ARM64.SlotsRoom.Stop
import LanternProofs.ARM64.SlotsRoom.Registry
import LanternProofs.ARM64.SlotsRoom.Scratch
import LanternProofs.ARM64.SlotsRoom.Epoch
import LanternProofs.ARM64.SlotsRoom.Prior
import LanternProofs.ARM64.SlotsRoom.BeginScan
import LanternProofs.ARM64.SlotsRoom.More
import LanternProofs.ARM64.SlotsRoom.Item
import LanternProofs.ARM64.SlotsRoom.Next
import LanternProofs.ARM64.SlotsRoom.Empty
import LanternProofs.ARM64.SlotsRoom.Report
import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Frame

namespace Lantern.ARM64.SlotsRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .arm64 (backend e m a) :=
  ⟨blockInit ha he,
   blockEpochs ha he,
   blockBatches ha he,
   blockField ha he,
   blockLimit ha he,
   blockEndOfPart ha he,
   blockUsed ha he,
   blockGrowth ha he,
   blockTurn ha he,
   blockStop ha he,
   blockRegistry ha he,
   blockScratch ha he,
   blockEpoch ha he,
   blockPrior ha he,
   blockBeginScan ha he,
   blockMore ha he,
   blockItem ha he,
   blockNext ha he,
   blockEmpty ha he,
   blockReport ha he,
   blockError ha he⟩

end Lantern.ARM64.SlotsRoom
