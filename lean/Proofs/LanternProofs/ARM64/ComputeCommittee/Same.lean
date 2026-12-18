import LanternProofs.ComputeCommitteePublic
import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Realize

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)



variable {j : Nat} {l l' : List Event}
theorem passCalls (ha : admitted e m a) (j : Nat) (tail log : List Event) :
    calls e (tail ++ pass e m a j log) =
      calls e tail ++ ["lantern_compute_shuffled_index"] ++ calls e log := by
  have childName : calls e (beforeChild e) = ["lantern_compute_shuffled_index"] := by
    change [e.calleeName (ShuffledIndex.startPC e)] = _
    rw [ha.1.call]
  rw [callsApp,pass,callsApp,callsApp,childName,
    show calls e (afterChild e a j (selected m a j)) = [] by rfl,List.append_nil,List.append_assoc]

theorem History.same {e' : Env} {m' : Reference.Memory}
    (ha : admitted e m a) (ha' : admitted e' m' a) (pub : SamePublic e e') (d : Public a m m')
    (h : History e m a j l) (h' : History e' m' a j l') :
    l = l' ∧ calls e l = calls e' l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 128) pub.2.2.2.2.2.1
  induction h generalizing l' with
  | start => cases h';exact ⟨rfl,rfl⟩
  | @step t log tail j prev tr ih =>
    cases h' with
    | @step t' log' tail' _ prev' tr' =>
      obtain ⟨eq,cs⟩ := ih prev'
      have hist := tr.hist
      have argsEq : child e a = child e' a := by simp only [child,buf,lo]
      rw [argsEq,d.first,d.size,d.seed] at hist

      have adm := tr.adm
      rw [argsEq] at adm
      obtain ⟨eq1,cs1⟩ := ShuffledIndex.sameTrace adm tr'.adm
        ⟨pub.1,pub.2.1,tr.call.sp.trans ((congrArg addr lo).trans tr'.call.sp.symm)⟩ hist tr'.hist
      have callsEq : calls e log = calls e' log' := cs1
      refine ⟨?_,by rw [passCalls ha,passCalls ha',cs,callsEq]⟩
      simp only [pass,beforeChild,afterChild,testEvents,setupEvents,loadEvents,writeEvents,
        ev,rd,wr,atPC,startPC,callEvent,ShuffledIndex.startPC,pub.1,pub.2.2.2.2.2.1,lo,eq,eq1,d.choice]

end Lantern.ARM64.ComputeCommittee
