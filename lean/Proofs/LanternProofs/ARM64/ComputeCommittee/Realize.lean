import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Total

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



theorem pack {f : State} {l : List Event}
    (res : result m a (get f 0).toNat f.mem.read8)
    (frame : ∀ q, ¬Writable a q → ¬stack e q → f.mem.read8 q = m q)
    (safe : Safe e a l) (total : l.length ≤ stepBound m a) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e f l) := by
  refine ⟨res,fun q hq => Or.inl (safe.access true q hq),?_,
    fun q nw _ ns => frame q nw ns,fun _ _ no => no.elim,fun _ => rfl,safe.names,
    stackUse_le_of_all e _ 864 safe.low,total,rfl⟩
  intro q hq
  exact (show Readable a q ∨ Writable a q from safe.access false q hq).imp id Or.inl


theorem realize (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Walk e e.state f l ∧ spec.Guarantees .arm64 stepBound (stack e) m a (project e f l) ∧
      machine.returned e f := by
  obtain ⟨f,l,walk,⟨ret,res,frame⟩,hist⟩ := execute he ha
  have h := traceBounds he ha hist
  exact ⟨f,expected e m a l,walk,pack res frame h.safe h.size,ret⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨f,l,w,g,r⟩ := realize he ha
  refine ⟨⟨f,_,l,w,rfl⟩,?_⟩
  intro f' run ex
  obtain ⟨l',w',rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique w w'
  exact ⟨g,r⟩


end Lantern.ARM64.ComputeCommittee
