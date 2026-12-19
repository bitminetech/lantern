import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.WeighJustificationAndFinalization.Frame

namespace Lantern.Proofs.ARM64.WeighJustificationAndFinalization

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64




theorem shiftSlot (s : State) (prog : Program) (pr : Preset) (d : Nat) :
    prog.evalInst (.bitfield .W64 .UBFM (r d) (r d) (GetIndexForNewBuilder.log2SlotsPerEpoch pr) 63) s =
      (put s d (get s d >>> GetIndexForNewBuilder.log2SlotsPerEpoch pr)).advancePC := by
  cases pr <;> rfl

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
