import LanternProofs.OnTickCalc
import LanternProofs.OnTick
import LanternProofs.ARM64.OnTick.Return

namespace Lantern.Proofs.ARM64.OnTick

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.OnTick Lantern.Proofs.OnTick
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)

theorem run (ha : admitted e m a) (he : Entry m a) :
    ∃ f, Walk e e.state f (trace e m a) ∧
      Returned e f ∧ result m a (get f 0).toNat f.mem.read8 ∧
      (∀ q, ¬writable a q → f.mem.read8 q = m q) := by
  obtain ⟨t,h,path,res,frame,zero⟩ :=
    route ha he (initial m a) rfl (funext ha.2.memory)
      (ready0 ha) (beginBank ha.2.memory a)
      (ha.2.argRegs 0 (by change 0 < 3; decide)) (ha.2.argRegs 1 (by change 1 < 3; decide)) (ha.2.argRegs 2 (by change 2 < 3; decide))
  obtain ⟨f,ret,hret,same,st⟩ := finish ha h (lastAt _)
  exact ⟨f,path ret,hret,by rw [st,zero,same];exact res,by rw [same];exact frame⟩

end Lantern.Proofs.ARM64.OnTick
