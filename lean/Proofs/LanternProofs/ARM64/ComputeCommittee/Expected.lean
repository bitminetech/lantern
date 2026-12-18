import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Same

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



variable {l l' : List Event} {e' : Env} {m' : Reference.Memory}

theorem trimLog (he : Entry m a) (no : ¬Layout m a) :
    expected e m a l = expected e m a [] := by
  unfold expected
  split
  · rfl
  rename_i nz
  unfold afterCount
  split
  · rename_i ix
    unfold afterIndex
    split
    · rename_i mul
      have g : Good m a := ⟨nz,ix,mul⟩
      have size (v : Valid m a) : afterSize e m a l = afterSize e m a [] := by
        have small : ¬24+8*width m a ≤ a.outBytes := fun cap => no ⟨he,v,cap⟩
        simp only [afterSize,ite_eq_right small]
      unfold afterDivide
      split
      · rename_i eq;rw [size (validRange g (.inl eq))]
      · unfold afterRange
        split
        · rfl
        · rename_i ok;rw [size (validRange g (.inr (Nat.le_of_not_lt ok)))]
    · rfl
  · rfl

theorem expectedSame (pub : SamePublic e e') (d : Public a m m') (eq : l = l')
    (cs : calls e l = calls e' l') :
    expected e m a l = expected e' m' a l' ∧ calls e (expected e m a l) = calls e' (expected e' m' a l') := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 128) pub.2.2.2.2.2.1
  have same : expected e m a l = expected e' m' a l' := by
    simp only [expected,afterCount,afterIndex,afterDivide,afterRange,afterSize,d.count,d.nextEq,d.mulEq,d.size,
      d.first,d.last,d.span,opening,sizeLog,metadata,testEvents,exit0,exit1,exit4,exit5,recover,
      front,startEvent,lastEvent,back,slots,ev,atPC,startPC,rd,wr,pub.1,pub.2.2.2.2.2.1,lo,eq]

  refine ⟨same,?_⟩
  simp only [expected,afterCount,afterIndex,afterDivide,afterRange,afterSize,d.count,d.nextEq,d.mulEq,d.size,
    d.first,d.last,d.span]
  repeat' split
  all_goals (simp only [callsApp,cs];rfl)


end Lantern.ARM64.ComputeCommittee
