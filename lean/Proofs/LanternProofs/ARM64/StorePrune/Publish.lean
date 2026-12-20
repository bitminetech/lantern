import LanternProofs.ARM64.StorePrune.StoreOps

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


theorem runPublish {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (start : (backend e m a).voting f a.validators s) :
    ∃ t, (backend e m a).done .success t ∧ Block e a s t [.publish] 4 ∧
      Stored (bytes s) (bytes t) (a.store+272) 8 (rank m a f a.blocks) := by
  have r := countWrite he ok
  have fit : rank m a f a.blocks < 2^64 :=
    Nat.lt_of_le_of_lt (rank_le _ _ _ _) (Nat.lt_trans (counts he).1 (by decide))
  obtain ⟨h,g19,g21,g20,g25,g9,g10⟩ := start
  obtain ⟨s93,h93,l93,w93,m93⟩ := op93 ha h (True) (by
    rw [g10,Nat.sub_self];exact iff_true_intro rfl)
  have b93 : s93.mem = s.mem := m93
  rw [ite_true] at h93
  obtain ⟨s102,h102,l102,w102,write⟩ := op102 ha h93 r (by rw [((w93 19).trans (g19))];exact addAddr _ 272) fit ((w93 25).trans (g25))
  unfold bytes at write;rw [b93] at write
  obtain ⟨s103,h103,l103,v103,w103,m103⟩ := op103 ha h102
  have b103 : s103.mem = s102.mem := m103
  have wrote : Stored (bytes s) (bytes s103) (a.store+272) 8 (rank m a f a.blocks) := by
    unfold bytes;rw [b103];exact write
  refine ⟨s103,⟨h103,v103⟩,?_,wrote⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact ((l93.join l102).join l103)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact writeAllowed r
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · exact keepBytes r wrote

end Lantern.Proofs.ARM64.StorePrune
