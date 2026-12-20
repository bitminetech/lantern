import LanternProofs.ARM64.StorePrune.ScanOps
import LanternProofs.StorePrune.Match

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


theorem runScan (ha : Admitted e m a) (he : Entry m a) (hi : i < a.blocks)
    (start : (backend e m a).scan (i+1) s) (mem : Unchanged m (bytes s) a) :
    ∃ t, (if root m a i = finalized m a then (backend e m a).hit i t else (backend e m a).scan i t) ∧
      Block e a s t [.scan i (matched m a i)] 18 ∧ bytes t = bytes s := by
  obtain ⟨h,g19,g21,g20,g23,g26,g22,g10,g11,g12,g13⟩ := start
  obtain ⟨s27,h27,l27,w27,m27⟩ := op27 ha h (False) (by
    rw [g22];exact iff_false_intro (nonzeroIndex he hi))
  have b27 : s27.mem = s.mem := m27
  rw [ite_false] at h27
  obtain ⟨s28,h28,l28,v28,w28,m28⟩ := op28 ha h27
  have g28v : get s28 22 = addr (i) := by
    rw [v28,((w27 22).trans (g22)),prevIndex]
  have b28 : s28.mem = s.mem := ((m28).trans (b27))
  obtain ⟨s29,h29,l29,v29,w29,m29⟩ := op29 ha h28
  have g29v : get s29 9 = addr (row a i) := by
    rw [v29,g28v,((w28 26 (by decide) (by decide)).trans (((w27 26).trans (g26)))),((w28 23 (by decide) (by decide)).trans (((w27 23).trans (g23)))),multAddr,addAddr,row]
  have b29 : s29.mem = s.mem := ((m29).trans (b28))
  have prior0 : 0 ≤ matched m a i := Nat.zero_le _
  have k19_s29 := ((w29 19 (by decide) (by decide)).trans (((w28 19 (by decide) (by decide)).trans (((w27 19).trans (g19))))))
  have k21_s29 := ((w29 21 (by decide) (by decide)).trans (((w28 21 (by decide) (by decide)).trans (((w27 21).trans (g21))))))
  have k20_s29 := ((w29 20 (by decide) (by decide)).trans (((w28 20 (by decide) (by decide)).trans (((w27 20).trans (g20))))))
  have k23_s29 := ((w29 23 (by decide) (by decide)).trans (((w28 23 (by decide) (by decide)).trans (((w27 23).trans (g23))))))
  have k26_s29 := ((w29 26 (by decide) (by decide)).trans (((w28 26 (by decide) (by decide)).trans (((w27 26).trans (g26))))))
  have k22_s29 := ((w29 22 (by decide) (by decide)).trans (g28v))
  have k10_s29 := ((w29 10 (by decide) (by decide)).trans (((w28 10 (by decide) (by decide)).trans (((w27 10).trans (g10))))))
  have k11_s29 := ((w29 11 (by decide) (by decide)).trans (((w28 11 (by decide) (by decide)).trans (((w27 11).trans (g11))))))
  have k12_s29 := ((w29 12 (by decide) (by decide)).trans (((w28 12 (by decide) (by decide)).trans (((w27 12).trans (g12))))))
  have k13_s29 := ((w29 13 (by decide) (by decide)).trans (((w28 13 (by decide) (by decide)).trans (((w27 13).trans (g13))))))
  have r0w : Read a (row a i+0) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z0w : u64At (bytes s) (row a i+0) = u64At m (row a i+0) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z0w
  have r1w : Read a (row a i+8) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z1w : u64At (bytes s) (row a i+8) = u64At m (row a i+8) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z1w
  obtain ⟨s30,r30,l30,v30x,v30y,w30,m30,sp30⟩ := readPair ha h29.ready (by decide) h29.sp 14 15 9 0
    (by decide) (by decide) (by decide) (by unfold inst;cases e.pr <;> rfl) (p:=row a i+0)
    (by rw [g29v];exact addAddr _ _) r0w r1w
  have h30 := h29.change r30 m30 sp30 (w30 18 (by decide) (by decide) (by decide))
  have a30x : get s30 14 = addr (u64At m (row a i+0)) := by
    rw [v30x,b29,z0w]
  have a30y : get s30 15 = addr (u64At m (row a i+8)) := by
    rw [v30y,b29,z1w]
  have b30 : s30.mem = s.mem := m30.trans b29
  obtain ⟨s31,h31,l31,w31,m31⟩ := op31 ha h30 (matched m a i < 2) (by
    rw [a30x,((w30 10 (by decide) (by decide) (by decide)).trans (k10_s29)),a30y,((w30 11 (by decide) (by decide) (by decide)).trans (k11_s29))];exact limb2_0 prior0)
  have b31 : s31.mem = s.mem := ((m31).trans (b30))
  by_cases stop2 : matched m a i < 2
  · rw [ite_eq_left stop2] at h31
    have miss : root m a i ≠ finalized m a := mt matches_root.mpr (by omega)
    simp only [ite_eq_right miss]
    refine ⟨s31,⟨h31,
      ((w31 19).trans (((w30 19 (by decide) (by decide) (by decide)).trans (k19_s29)))),
      ((w31 21).trans (((w30 21 (by decide) (by decide) (by decide)).trans (k21_s29)))),
      ((w31 20).trans (((w30 20 (by decide) (by decide) (by decide)).trans (k20_s29)))),
      ((w31 23).trans (((w30 23 (by decide) (by decide) (by decide)).trans (k23_s29)))),
      ((w31 26).trans (((w30 26 (by decide) (by decide) (by decide)).trans (k26_s29)))),
      ((w31 22).trans (((w30 22 (by decide) (by decide) (by decide)).trans (k22_s29)))),
      ((w31 10).trans (((w30 10 (by decide) (by decide) (by decide)).trans (k10_s29)))),
      ((w31 11).trans (((w30 11 (by decide) (by decide) (by decide)).trans (k11_s29)))),
      ((w31 12).trans (((w30 12 (by decide) (by decide) (by decide)).trans (k12_s29)))),
      ((w31 13).trans (((w30 13 (by decide) (by decide) (by decide)).trans (k13_s29))))⟩,?_,by unfold bytes;rw [b31]⟩
    constructor
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left stop2];exact ((((l27.join l28).join l29).join l30).join l31)
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left stop2]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed r0w
        | with_reducible exact readAllowed r1w
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left stop2,List.length_cons,List.length_nil]
    · intro x _;unfold bytes;rw [b31]
  rw [ite_eq_right stop2] at h31
  have prior2 := Nat.le_of_not_gt stop2
  have k19_s31 := ((w31 19).trans (((w30 19 (by decide) (by decide) (by decide)).trans (k19_s29))))
  have k21_s31 := ((w31 21).trans (((w30 21 (by decide) (by decide) (by decide)).trans (k21_s29))))
  have k20_s31 := ((w31 20).trans (((w30 20 (by decide) (by decide) (by decide)).trans (k20_s29))))
  have k23_s31 := ((w31 23).trans (((w30 23 (by decide) (by decide) (by decide)).trans (k23_s29))))
  have k26_s31 := ((w31 26).trans (((w30 26 (by decide) (by decide) (by decide)).trans (k26_s29))))
  have k22_s31 := ((w31 22).trans (((w30 22 (by decide) (by decide) (by decide)).trans (k22_s29))))
  have k10_s31 := ((w31 10).trans (((w30 10 (by decide) (by decide) (by decide)).trans (k10_s29))))
  have k11_s31 := ((w31 11).trans (((w30 11 (by decide) (by decide) (by decide)).trans (k11_s29))))
  have k12_s31 := ((w31 12).trans (((w30 12 (by decide) (by decide) (by decide)).trans (k12_s29))))
  have k13_s31 := ((w31 13).trans (((w30 13 (by decide) (by decide) (by decide)).trans (k13_s29))))
  have k9_s31 := ((w31 9).trans (((w30 9 (by decide) (by decide) (by decide)).trans (g29v))))
  have r2w : Read a (row a i+16) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z2w : u64At (bytes s) (row a i+16) = u64At m (row a i+16) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z2w
  have r3w : Read a (row a i+24) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z3w : u64At (bytes s) (row a i+24) = u64At m (row a i+24) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z3w
  obtain ⟨s34,r34,l34,v34x,v34y,w34,m34,sp34⟩ := readPair ha h31.ready (by decide) h31.sp 14 15 9 16
    (by decide) (by decide) (by decide) (by unfold inst;cases e.pr <;> rfl) (p:=row a i+16)
    (by rw [k9_s31];exact addAddr _ _) r2w r3w
  have h34 := h31.change r34 m34 sp34 (w34 18 (by decide) (by decide) (by decide))
  have a34x : get s34 14 = addr (u64At m (row a i+16)) := by
    rw [v34x,b31,z2w]
  have a34y : get s34 15 = addr (u64At m (row a i+24)) := by
    rw [v34y,b31,z3w]
  have b34 : s34.mem = s.mem := m34.trans b31
  obtain ⟨s35,h35,l35,w35,m35⟩ := op35 ha h34 (matched m a i < 4) (by
    rw [a34x,((w34 12 (by decide) (by decide) (by decide)).trans (k12_s31)),a34y,((w34 13 (by decide) (by decide) (by decide)).trans (k13_s31))];exact limb2_2 prior2)
  have b35 : s35.mem = s.mem := ((m35).trans (b34))
  by_cases stop4 : matched m a i < 4
  · rw [ite_eq_left stop4] at h35
    have miss : root m a i ≠ finalized m a := mt matches_root.mpr (by omega)
    simp only [ite_eq_right miss]
    refine ⟨s35,⟨h35,
      ((w35 19).trans (((w34 19 (by decide) (by decide) (by decide)).trans (k19_s31)))),
      ((w35 21).trans (((w34 21 (by decide) (by decide) (by decide)).trans (k21_s31)))),
      ((w35 20).trans (((w34 20 (by decide) (by decide) (by decide)).trans (k20_s31)))),
      ((w35 23).trans (((w34 23 (by decide) (by decide) (by decide)).trans (k23_s31)))),
      ((w35 26).trans (((w34 26 (by decide) (by decide) (by decide)).trans (k26_s31)))),
      ((w35 22).trans (((w34 22 (by decide) (by decide) (by decide)).trans (k22_s31)))),
      ((w35 10).trans (((w34 10 (by decide) (by decide) (by decide)).trans (k10_s31)))),
      ((w35 11).trans (((w34 11 (by decide) (by decide) (by decide)).trans (k11_s31)))),
      ((w35 12).trans (((w34 12 (by decide) (by decide) (by decide)).trans (k12_s31)))),
      ((w35 13).trans (((w34 13 (by decide) (by decide) (by decide)).trans (k13_s31))))⟩,?_,by unfold bytes;rw [b35]⟩
    constructor
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right (Nat.not_lt.mpr prior2)];exact ((((((l27.join l28).join l29).join l30).join l31).join l34).join l35)
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right (Nat.not_lt.mpr prior2)]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed r0w
        | with_reducible exact readAllowed r1w
        | with_reducible exact readAllowed r2w
        | with_reducible exact readAllowed r3w
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right (Nat.not_lt.mpr prior2),List.length_cons,List.length_nil]
    · intro x _;unfold bytes;rw [b35]
  rw [ite_eq_right stop4] at h35
  have prior4 := Nat.le_of_not_gt stop4
  have found : matched m a i = 4 := Nat.le_antisymm (matched_le _ _ _) prior4
  simp only [ite_eq_left (matches_root.mp found)]
  refine ⟨s35,⟨h35,
    ((w35 19).trans (((w34 19 (by decide) (by decide) (by decide)).trans (k19_s31)))),
    ((w35 21).trans (((w34 21 (by decide) (by decide) (by decide)).trans (k21_s31)))),
    ((w35 20).trans (((w34 20 (by decide) (by decide) (by decide)).trans (k20_s31)))),
    ((w35 23).trans (((w34 23 (by decide) (by decide) (by decide)).trans (k23_s31)))),
    ((w35 26).trans (((w34 26 (by decide) (by decide) (by decide)).trans (k26_s31)))),
    ((w35 22).trans (((w34 22 (by decide) (by decide) (by decide)).trans (k22_s31))))⟩,?_,by unfold bytes;rw [b35]⟩
  constructor
  · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right (Nat.not_lt.mpr prior2)];exact ((((((l27.join l28).join l29).join l30).join l31).join l34).join l35)
  · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right (Nat.not_lt.mpr prior2)]
    apply localSafe
    all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact readAllowed r0w
      | with_reducible exact readAllowed r1w
      | with_reducible exact readAllowed r2w
      | with_reducible exact readAllowed r3w
  · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right (Nat.not_lt.mpr prior2),List.length_cons,List.length_nil]
  · intro x _;unfold bytes;rw [b35]

end Lantern.Proofs.ARM64.StorePrune
