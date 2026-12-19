import LanternProofs.ARM64.AddBuilderToRegistry.Scan
import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Return

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.AddBuilderToRegistry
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
      Returned e f ∧ result m a (get f 0).toNat f.mem.read8 ∧
      (∀ q, ¬Writable a q → f.mem.read8 q = m q) := by
  obtain ⟨s0,h0,p0,b0,v0_0,v0_1,v0_2,v0_3,v0_4,v0_5,v0_7,v0_8,v0_6,v0_9⟩ := runInit ha he (ready0 ha) (funext ha.2.memory)
      (ha.2.argRegs 0 (by change 0 < 6; decide))
      (ha.2.argRegs 1 (by change 1 < 6; decide))
      (ha.2.argRegs 2 (by change 2 < 6; decide))
      (ha.2.argRegs 3 (by change 3 < 6; decide))
      (ha.2.argRegs 4 (by change 4 < 6; decide))
      (ha.2.argRegs 5 (by change 5 < 6; decide))
  obtain ⟨t,h,steps,res,frame⟩ :=
    scan ha he 0 a.count (Nat.zero_add _) he.indexEq h0 b0 v0_0 v0_1 v0_2 v0_3 v0_4 v0_5 v0_7 v0_8 v0_6 v0_9
  have path := p0.join steps
  obtain ⟨f,ret,hret,same,st⟩ := finish ha h (lastAt m a)
  exact ⟨f,path ret,hret,by rw [st,same];exact res,by rw [same];exact frame⟩


end Lantern.Proofs.ARM64.AddBuilderToRegistry
