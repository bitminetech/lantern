import LanternProofs.ARM64.StorePrune.CopyLoop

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


theorem runShift {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (le : j ≤ i) (start : Paired e m a f i j s) :
    ∃ t, Fixed e m a f i j t ∧ Piece e a s t (if i = j then [] else [ev e 79, ev e 80, ev e 81] ++ copyLog e a i j (stride a.preset/8) 0) 439 ∧ Moved (bytes s) (bytes t) a i j := by
  obtain ⟨h,g19,g21,g20,g23,g26,g22,g24,g25,g11,g13,g12,g10⟩ := start
  by_cases same : i = j
  · rw [ite_eq_left same] at h
    simp only [ite_eq_left same]
    exact ⟨s,⟨h,
      g19,
      g21,
      g20,
      g23,
      g26,
      g22,
      g24,
      g25,
      g11,
      g13,
      g12⟩,(Piece.nil _ _ _).relax (by decide),by rw [same];exact Moved.same _ _ _⟩
  rw [ite_eq_right same] at h
  have size := wordsFit a
  have lt := Nat.lt_of_le_of_ne le (Ne.symm same)
  obtain ⟨s79,h79,l79,v79,w79,m79⟩ := op79 ha h
  have b79 : s79.mem = s.mem := m79
  have count : get s79 14 = addr (stride a.preset/8) := by
    rw [v79,ha.preset];cases a.preset <;> rfl
  obtain ⟨s80,h80,l80,v80,w80,m80⟩ := op80 ha h79
  have g80v : get s80 15 = addr (row a i) := by
    rw [v80,((w79 10 (by decide) (by decide)).trans (g10))]
  have b80 : s80.mem = s.mem := ((m80).trans (b79))
  obtain ⟨s81,h81,l81,v81,w81,m81⟩ := op81 ha h80
  have g81v : get s81 16 = addr (row a j) := by
    rw [v81,((w80 11 (by decide) (by decide)).trans (((w79 11 (by decide) (by decide)).trans (g11))))]
  have b81 : s81.mem = s.mem := ((m81).trans (b80))
  have first : Remaining e m a f i j 0 (stride a.preset/8) s81 := by
    unfold Remaining
    rw [ite_eq_right (Nat.ne_of_gt size.1)]
    exact ⟨h81,
      ((w81 19 (by decide) (by decide)).trans (((w80 19 (by decide) (by decide)).trans (((w79 19 (by decide) (by decide)).trans (g19)))))),
      ((w81 21 (by decide) (by decide)).trans (((w80 21 (by decide) (by decide)).trans (((w79 21 (by decide) (by decide)).trans (g21)))))),
      ((w81 20 (by decide) (by decide)).trans (((w80 20 (by decide) (by decide)).trans (((w79 20 (by decide) (by decide)).trans (g20)))))),
      ((w81 23 (by decide) (by decide)).trans (((w80 23 (by decide) (by decide)).trans (((w79 23 (by decide) (by decide)).trans (g23)))))),
      ((w81 26 (by decide) (by decide)).trans (((w80 26 (by decide) (by decide)).trans (((w79 26 (by decide) (by decide)).trans (g26)))))),
      ((w81 22 (by decide) (by decide)).trans (((w80 22 (by decide) (by decide)).trans (((w79 22 (by decide) (by decide)).trans (g22)))))),
      ((w81 24 (by decide) (by decide)).trans (((w80 24 (by decide) (by decide)).trans (((w79 24 (by decide) (by decide)).trans (g24)))))),
      ((w81 25 (by decide) (by decide)).trans (((w80 25 (by decide) (by decide)).trans (((w79 25 (by decide) (by decide)).trans (g25)))))),
      ((w81 11 (by decide) (by decide)).trans (((w80 11 (by decide) (by decide)).trans (((w79 11 (by decide) (by decide)).trans (g11)))))),
      ((w81 13 (by decide) (by decide)).trans (((w80 13 (by decide) (by decide)).trans (((w79 13 (by decide) (by decide)).trans (g13)))))),
      ((w81 12 (by decide) (by decide)).trans (((w80 12 (by decide) (by decide)).trans (((w79 12 (by decide) (by decide)).trans (g12)))))),
      ((w81 15 (by decide) (by decide)).trans (g80v)),
      g81v,
      ((w81 14 (by decide) (by decide)).trans (((w80 14 (by decide) (by decide)).trans (count))))⟩
  have init : Piece e a s s81 ([ev e 79, ev e 80, ev e 81]) 3 := by
    constructor
    · exact (l79.join (l80.join l81))
    ·
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
    · simp only [List.cons_append,List.nil_append,List.append_nil,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b81]
  have pref : Lantern.Reference.StorePrune.Prefix (bytes s) (bytes s81) a i j (8 * 0) := by
    unfold bytes;rw [b81];exact Lantern.Reference.StorePrune.Prefix.empty _ _ _ _
  obtain ⟨t,ht,l,done⟩ := runCopy ha he ok hi lt (Nat.zero_add _) first pref
  refine ⟨t,ht,?_,done⟩
  simp only [ite_eq_right same]
  exact (init.join l).relax (by omega)

end Lantern.Proofs.ARM64.StorePrune
