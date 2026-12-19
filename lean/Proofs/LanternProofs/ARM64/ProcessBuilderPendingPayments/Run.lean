import LanternProofs.ARM64.ProcessBuilderPendingPayments.Route
import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Return

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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

theorem run (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule a last path) :
    ∃ f, Walk e e.state f (trace e a last path) ∧
      Returned e f ∧ Result m a (get f 0).toNat f.mem.read8 ∧
      (∀ q, ¬Writable a q → f.mem.read8 q = m q) := by
  obtain ⟨t,h,steps,frame,res⟩ := route ha he sched (ready0 ha) (funext ha.2.memory)
      (ha.2.argRegs 0 (by change 0 < 4; decide))
      (ha.2.argRegs 1 (by change 1 < 4; decide))
      (ha.2.argRegs 2 (by change 2 < 4; decide))
      (ha.2.argRegs 3 (by change 3 < 4; decide))
  obtain ⟨f,ret,hret,same,st⟩ := finish ha h (lastAt last)
  exact ⟨f,steps ret,hret,by rw [st,same];exact res,by rw [same];exact frame⟩



end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
