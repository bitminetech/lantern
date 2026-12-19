import LanternProofs.ARM64.BeaconStateCopy.Init
import LanternProofs.ARM64.BeaconStateCopy.Report
import LanternProofs.ARM64.BeaconStateCopy.Move

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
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

open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .arm64 (backend e m a) :=
  ⟨blockInit ha he,
    blockMove ha he,
    blockLoad ha he,
    blockSimple ha he,
    blockBeginscan ha he,
    blockMore ha he,
    blockLast ha he,
    blockQuery ha he,
    blockMultiply ha he,
    blockMinimum ha he,
    blockAdd ha he,
    blockTurn ha he,
    blockReport ha he,
    blockError ha he⟩

end Lantern.ARM64.BeaconStateCopy
