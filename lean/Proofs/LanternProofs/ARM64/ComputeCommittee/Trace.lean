import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Expected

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
theorem sameTrace (he : Entry m a) (he' : Entry m' a)
    (ha : admitted e m a) (ha' : admitted e' m' a) (pub : SamePublic e e') (d : Public a m m')
    (h : Layout m a → History e m a (width m a) l)
    (h' : Layout m' a → History e' m' a (width m' a) l') :
    expected e m a l = expected e' m' a l' ∧ calls e (expected e m a l) = calls e' (expected e' m' a l') := by
  by_cases ok : Layout m a
  · have tr := h' (d.layout he' ok)
    rw [← d.span] at tr
    have eq := History.same ha ha' pub d (h ok) tr
    exact expectedSame pub d eq.1 eq.2
  · have rev : Public a m' m := ⟨d.size.symm,d.seed.symm,d.ix.symm,d.count.symm⟩
    have no : ¬Layout m' a := fun h => ok (rev.layout he h)
    rw [trimLog he ok,trimLog he' no]
    exact expectedSame pub d rfl rfl

end Lantern.ARM64.ComputeCommittee
