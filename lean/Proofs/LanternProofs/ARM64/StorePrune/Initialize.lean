import LanternProofs.ARM64.StorePrune.EmptyOps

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


theorem runAbsent (ha : Admitted e m a) (start : (backend e m a).scan 0 s) :
    ∃ t, (backend e m a).done .unknown t ∧ Block e a s t [.absent] 3 ∧ bytes t = bytes s := by
  obtain ⟨h,g19,g21,g20,g23,g26,g22,g10,g11,g12,g13⟩ := start
  obtain ⟨s27,h27,l27,w27,m27⟩ := op27 ha h (True) (by
    exact iff_true_intro g22)
  have b27 : s27.mem = s.mem := m27
  rw [ite_true] at h27
  obtain ⟨s111,h111,l111,v111,w111,m111⟩ := op111 ha h27
  have b111 : s111.mem = s.mem := ((m111).trans (b27))
  refine ⟨s111,⟨h111,v111⟩,?_,by unfold bytes;rw [b111]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (l27.join l111)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b111]

theorem runInitialize {f : Nat} (ha : Admitted e m a) (start : (backend e m a).hit f s) :
    ∃ t, (backend e m a).marking f 0 t ∧ Block e a s t [.initialize] 2 ∧ bytes t = bytes s := by
  obtain ⟨h,g19,g21,g20,g23,g26,g22⟩ := start
  obtain ⟨s38,h38,l38,v38,w38,m38⟩ := op38 ha h
  have b38 : s38.mem = s.mem := m38
  obtain ⟨s39,h39,l39,v39,w39,m39⟩ := op39 ha h38
  have b39 : s39.mem = s.mem := ((m39).trans (b38))
  refine ⟨s39,⟨h39,
    ((w39 19 (by decide) (by decide)).trans (((w38 19 (by decide) (by decide)).trans (g19)))),
    ((w39 21 (by decide) (by decide)).trans (((w38 21 (by decide) (by decide)).trans (g21)))),
    ((w39 20 (by decide) (by decide)).trans (((w38 20 (by decide) (by decide)).trans (g20)))),
    ((w39 23 (by decide) (by decide)).trans (((w38 23 (by decide) (by decide)).trans (g23)))),
    ((w39 26 (by decide) (by decide)).trans (((w38 26 (by decide) (by decide)).trans (g26)))),
    ((w39 22 (by decide) (by decide)).trans (((w38 22 (by decide) (by decide)).trans (g22)))),
    ((w39 24 (by decide) (by decide)).trans (v38)),
    v39⟩,?_,by unfold bytes;rw [b39]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (l38.join l39)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b39]

end Lantern.Proofs.ARM64.StorePrune
