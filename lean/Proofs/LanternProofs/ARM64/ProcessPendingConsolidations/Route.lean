import LanternProofs.ConsolidationsAgreement
import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Traverse

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.ProcessPendingConsolidations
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}

variable {path : Tape}

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule a last path)
    (h : Ready e 0 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.config))
    (g2 : get s 2 = addr (a.scratch))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e (returnAt last) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Unchanged m a t.mem.read8 ∧
      Result a (get t 0).toNat t.mem.read8 := by
  have read : Progress m a s.mem.read8 a.balances := by rw [orig];exact Lantern.Proofs.ProcessPendingConsolidations.begin he
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_11,v1_10⟩ := runInit ha he read h g0 g1 g2 g3
  cases sched with
  | @go k err ys hist =>
    have read1 : Progress m a s1.mem.read8 a.balances := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,xsDone,qDone,output,st⟩ := traverseAll ha he hist (Nat.zero_add _) read1 h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_11 v1_10
    exact ⟨s2,h2,p1.join (p2),b2,by rw [st];exact ⟨rfl,k,ys,err,hist,output,xsDone,qDone,agreement he hist⟩⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
