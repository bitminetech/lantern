import LanternProofs.ARM64.GetBuilderWithdrawals.Route
import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Return

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}

theorem run (ha : admitted e m a) (he : Entry m a) :
    ∃ f, Walk e e.state f (trace e m a) ∧
      Returned e f ∧ Result m a (get f 0).toNat f.mem.read8 ∧
      (∀ q, ¬Writable a q → f.mem.read8 q = m q) := by
  obtain ⟨t,h,path,res,frame⟩ := route ha he (ready0 ha) (funext ha.2.memory)
      (ha.2.argRegs 0 (by change 0 < 4; decide))
      (ha.2.argRegs 1 (by change 1 < 4; decide))
      (ha.2.argRegs 2 (by change 2 < 4; decide))
      (ha.2.argRegs 3 (by change 3 < 4; decide))
  obtain ⟨f,ret,hret,same,st⟩ := finish ha h (lastAt a)
  exact ⟨f,path ret,hret,by rw [st,same];exact res,by rw [same];exact frame⟩



end Lantern.Proofs.ARM64.GetBuilderWithdrawals
