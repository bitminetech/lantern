import LanternProofs.ARM64.StorePrune.MarkOps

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


theorem runSkip {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (start : (backend e m a).copying f i s)
    (inv : Rows m (bytes s) a f i) (dead : keep m a f i = false) :
    ∃ t, (backend e m a).copying f (i+1) t ∧ Block e a s t [.skip i] 469 ∧ bytes t = bytes s := by
  obtain ⟨h,g19,g21,g20,g23,g26,g22,g24,g25⟩ := start
  obtain ⟨s61,h61,l61,w61,m61⟩ := op61 ha h (False) (by
    rw [g21,g24,asNat (blocksFit he),asNat (Nat.lt_trans hi (blocksFit he))];exact iff_false_intro (Nat.not_le.mpr hi))
  have b61 : s61.mem = s.mem := m61
  rw [ite_false] at h61
  have read := (cellWrite he ok hi).toRead
  have val := inv.entries i hi
  simp only [remap,ite_eq_left hi,dead,Bool.false_eq_true,ite_false] at val
  unfold bytes at val
  obtain ⟨s63,h63,l63,v63,w63,m63⟩ := op63 ha h61 read (by rw [((w61 20).trans (g20)),((w61 24).trans (g24))];exact cellShift _ _)
  have g63v : get s63 9 = addr (missing) := by
    rw [v63,b61,val]
  have b63 : s63.mem = s.mem := ((m63).trans (b61))
  obtain ⟨s64,h64,l64,w64,m64⟩ := op64 ha h63 (True) (by
    rw [g63v];exact iff_true_intro rfl)
  have b64 : s64.mem = s.mem := ((m64).trans (b63))
  rw [ite_true] at h64
  obtain ⟨s88,h88,l88,v88,w88,m88⟩ := op88 ha h64
  have g88v : get s88 24 = addr (i+1) := by
    rw [v88,((w64 24).trans (((w63 24 (by decide) (by decide)).trans (((w61 24).trans (g24)))))),incAddr]
  have b88 : s88.mem = s.mem := ((m88).trans (b64))
  obtain ⟨s89,h89,l89,w89,m89⟩ := op89 ha h88
  have b89 : s89.mem = s.mem := ((m89).trans (b88))
  refine ⟨s89,⟨h89,
    ((w89 19).trans (((w88 19 (by decide) (by decide)).trans (((w64 19).trans (((w63 19 (by decide) (by decide)).trans (((w61 19).trans (g19)))))))))),
    ((w89 21).trans (((w88 21 (by decide) (by decide)).trans (((w64 21).trans (((w63 21 (by decide) (by decide)).trans (((w61 21).trans (g21)))))))))),
    ((w89 20).trans (((w88 20 (by decide) (by decide)).trans (((w64 20).trans (((w63 20 (by decide) (by decide)).trans (((w61 20).trans (g20)))))))))),
    ((w89 23).trans (((w88 23 (by decide) (by decide)).trans (((w64 23).trans (((w63 23 (by decide) (by decide)).trans (((w61 23).trans (g23)))))))))),
    ((w89 26).trans (((w88 26 (by decide) (by decide)).trans (((w64 26).trans (((w63 26 (by decide) (by decide)).trans (((w61 26).trans (g26)))))))))),
    ((w89 22).trans (((w88 22 (by decide) (by decide)).trans (((w64 22).trans (((w63 22 (by decide) (by decide)).trans (((w61 22).trans (g22)))))))))),
    ((w89 24).trans (g88v)),
    ((w89 25).trans (((w88 25 (by decide) (by decide)).trans (((w64 25).trans (((w63 25 (by decide) (by decide)).trans (((w61 25).trans (g25))))))))))⟩,?_,by unfold bytes;rw [b89]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact ((((l61.join l63).join l64).join l88).join l89)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact readAllowed read
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b89]

end Lantern.Proofs.ARM64.StorePrune
