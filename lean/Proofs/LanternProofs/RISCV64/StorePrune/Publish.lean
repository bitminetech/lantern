import LanternProofs.RISCV64.StorePrune.StoreOps

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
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
  obtain ⟨h,g9,g19,g18,g23,g5,g6⟩ := start
  obtain ⟨s330,h330,l330,w330,m330⟩ := op330 ha h (True) (by
    rw [g6,Nat.sub_self];exact iff_true_intro rfl)
  have b330 : s330.cpu.mem = s.cpu.mem := m330
  rw [ite_true] at h330
  obtain ⟨s362,h362,l362,w362,write⟩ := op362 ha h330 r (by rw [((w330 9).trans (g9))];exact addAddr _ 272) fit ((w330 23).trans (g23))
  unfold bytes at write;rw [b330] at write
  obtain ⟨s366,h366,l366,w366⟩ := op366 ha h362
  have b366 : s366.cpu.mem = s362.cpu.mem := w366.mem
  have wrote : Stored (bytes s) (bytes s366) (a.store+272) 8 (rank m a f a.blocks) := by
    unfold bytes;rw [b366];exact write
  refine ⟨s366,⟨h366,w366.value⟩,?_,wrote⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact ((l330.join l362).join l366)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact writeAllowed r
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · exact keepBytes r wrote

end Lantern.Proofs.RISCV64.StorePrune
