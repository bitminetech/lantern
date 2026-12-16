import LanternProofs.ARM64.SeenAddBits.Advance

namespace Lantern.ARM64.SeenAddBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBits
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}


theorem exitRun (he : Entry m a) (ha : admitted e m a) (b : Cursor e m a 256 s 35) :
    Runs e m a s [quiet e 35,quiet e 36] :=
  finish ha b.live.run b.live.pc b.live.code b.live.sp b.live.fp b.live.saved 0
    (op _ ⟨35,by decide⟩) (op _ ⟨36,by decide⟩) (b.progress.finish he)

end Lantern.ARM64.SeenAddBits
