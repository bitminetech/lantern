import LanternProofs.X86_64.StorePrune.StoreOps

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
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
  obtain ⟨h,grbx,gr12,grbp,gr8,grsi,grcx⟩ := start
  obtain ⟨s340,h340,l340,w340,m340⟩ := op340 ha h (True) (by
    rw [grcx,Nat.sub_self];exact iff_true_intro rfl)
  have b340 : s340.mem = s.mem := m340
  rw [ite_true] at h340
  obtain ⟨s372,h372,l372,w372,write⟩ := op372 ha h340 r (by rw [((congrArg (fun x : Regs => x.get .rbx) w340).trans (grbx))];exact addAddr _ 272) fit ((congrArg (fun x : Regs => x.get .r8) w340).trans (gr8))
  unfold bytes at write;rw [b340] at write
  obtain ⟨s379,h379,l379,v379,w379,m379⟩ := op379 ha h372
  have b379 : s379.mem = s372.mem := m379
  have wrote : Stored (bytes s) (bytes s379) (a.store+272) 8 (rank m a f a.blocks) := by
    unfold bytes;rw [b379];exact write
  refine ⟨s379,⟨h379,v379⟩,?_,wrote⟩
  constructor
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact ((l340.join l372).join l379)
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | with_reducible exact writeAllowed r
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · exact keepBytes r wrote

end Lantern.Proofs.X86_64.StorePrune
