import LanternProofs.ARM64.StorePrune.Shift
import LanternProofs.ARM64.StorePrune.Mark
import LanternProofs.ARM64.StorePrune.Replace

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem runRelocate {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hf : f ≤ i) (hi : i < a.blocks) (start : (backend e m a).copying f i s)
    (inv : Rows m (bytes s) a f i) (live : keep m a f i) :
    ∃ t c d, (backend e m a).copying f (i+1) t ∧
      Block e a s t [.relocate i f (rank m a f i) (parent m a i) (payloadParent m a i)] 469 ∧
      Moved (bytes s) c a i (rank m a f i) ∧
      Stored c d (row a (rank m a f i)+80) 8 (parentIndex m a f i) ∧
      Stored d (bytes t) (row a (rank m a f i)+264) 8 (payloadIndex m a f i) := by
  have le := rank_le m a f i
  have hj := Nat.lt_of_le_of_lt le hi
  obtain ⟨s1,h1,l1,b1⟩ := runPositions ha he ok hf hi start inv live
  obtain ⟨s2,h2,l2,b2⟩ := runPayload ha he ok hi hj h1 (by rw [b1];exact inv)
  obtain ⟨s3,h3,l3,mv⟩ := runShift ha he ok hi le h2
  obtain ⟨t,d,ht,l4,w1,w2⟩ := runReplace ha he ok hi hj live h3
  rw [b2,b1] at mv
  refine ⟨t,bytes s3,d,ht,?_,mv,w1,w2⟩
  have path := ((l1.join l2).join l3).join l4
  have walk := path.run
  have safe := path.valid
  have cost := path.cost
  refine ⟨?_,?_,?_,path.unchanged⟩
  all_goals simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] at walk safe cost ⊢
  · exact walk
  · exact safe
  · exact cost

theorem steps (ha : Admitted e m a) (he : Entry m a) : Steps m a (backend e m a) where
  gate := fun h => runGate ha he h
  prepare := fun ok h mem => runPrepare ha he ok h mem
  scan := fun hi h mem => runScan ha he hi h mem
  absent := fun h => runAbsent ha h
  startIndex := fun _ h => runInitialize ha h
  markOne := fun ok hf hi h inv => runMark ha he ok hf hi h inv
  beginCopy := fun _ h => runBeginCopy ha h
  skip := fun ok _ hi h inv dead => runSkip ha he ok hi h inv dead
  relocate := fun ok hf hi h inv live => runRelocate ha he ok hf hi h inv live
  beginVotes := fun _ h inv => runBeginVotes ha he h inv
  vote := fun ok hi h inv => runVote ha he ok hi h inv
  publish := fun ok h => runPublish ha he ok h

end Lantern.Proofs.ARM64.StorePrune
