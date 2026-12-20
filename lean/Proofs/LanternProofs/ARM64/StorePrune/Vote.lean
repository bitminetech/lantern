import LanternProofs.ARM64.StorePrune.VoteOps
import LanternProofs.StorePrune.Numbers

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


theorem runVote {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.validators) (start : (backend e m a).voting f i s) (inv : Votes m (bytes s) a f i) :
    ∃ t, (backend e m a).voting f (i+1) t ∧ Block e a s t [.vote i (latest m a i)] 16 ∧
      if latest m a i < a.blocks then
        Stored (bytes s) (bytes t) (voter a i+8) 8 (remap m a f (latest m a i))
      else bytes t = bytes s := by
  have v := voterWrite he ok hi
  have cur := Votes.read he inv hi
  change u64At (bytes s) (voter a i+8) = latest m a i at cur
  unfold bytes at cur
  have lt : latest m a i < 2^64 := GetCurrentStoreEpoch.u64At_lt _ _
  obtain ⟨h,g19,g21,g20,g25,g9,g10⟩ := start
  obtain ⟨s93,h93,l93,w93,m93⟩ := op93 ha h (False) (by
    rw [g10];exact iff_false_intro (voteLeft he hi))
  have b93 : s93.mem = s.mem := m93
  rw [ite_false] at h93
  obtain ⟨s94,h94,l94,v94,w94,m94⟩ := op94 ha h93 v.toRead (by rw [((w93 9).trans (g9))];exact addAddr _ 8)
  have g94v : get s94 11 = addr (latest m a i) := by
    rw [v94,b93,cur]
  have b94 : s94.mem = s.mem := ((m94).trans (b93))
  obtain ⟨s95,h95,l95,w95,m95⟩ := op95 ha h94 (a.blocks ≤ latest m a i) (by
    rw [((w94 21 (by decide) (by decide)).trans (((w93 21).trans (g21)))),g94v,asNat (blocksFit he),asNat lt])
  have b95 : s95.mem = s.mem := ((m95).trans (b94))
  have k21_s95 := ((w95 21).trans (((w94 21 (by decide) (by decide)).trans (((w93 21).trans (g21))))))
  have k9_s95 := ((w95 9).trans (((w94 9 (by decide) (by decide)).trans (((w93 9).trans (g9))))))
  have k10_s95 := ((w95 10).trans (((w94 10 (by decide) (by decide)).trans (((w93 10).trans (g10))))))
  have k20_s95 := ((w95 20).trans (((w94 20 (by decide) (by decide)).trans (((w93 20).trans (g20))))))
  by_cases valid : latest m a i < a.blocks
  · rw [ite_eq_right (Nat.not_le.mpr valid)] at h95
    have cellR := (cellWrite he ok valid).toRead
    have val := inv.entries _ valid
    unfold bytes at val
    obtain ⟨s97,h97,l97,v97,w97,m97⟩ := op97 ha h95 cellR (by rw [k20_s95,((w95 11).trans (g94v))];exact cellShift _ _)
    have g97v : get s97 11 = addr (remap m a f (latest m a i)) := by
      rw [v97,b95,val]
    have b97 : s97.mem = s.mem := ((m97).trans (b95))
    obtain ⟨s98,h98,l98,w98,write⟩ := op98 ha h97 v (by rw [((w97 9 (by decide) (by decide)).trans (k9_s95))];exact addAddr _ 8) (remapFit (f:=f) he valid) g97v
    unfold bytes at write;rw [b97] at write
    obtain ⟨s99,h99,l99,v99,w99,m99⟩ := op99 ha h98
    have g99v : get s99 9 = addr (voter a (i+1)) := by
      rw [v99,((w98 9).trans (((w97 9 (by decide) (by decide)).trans (k9_s95)))),voterNext]
    have b99 : s99.mem = s98.mem := m99
    obtain ⟨s100,h100,l100,v100,w100,m100⟩ := op100 ha h99
    have g100v : get s100 10 = addr (a.validators-(i+1)) := by
      rw [v100,((w99 10 (by decide) (by decide)).trans (((w98 10).trans (((w97 10 (by decide) (by decide)).trans (k10_s95)))))),voteDec hi]
    have b100 : s100.mem = s98.mem := ((m100).trans (b99))
    obtain ⟨s101,h101,l101,w101,m101⟩ := op101 ha h100
    have b101 : s101.mem = s98.mem := ((m101).trans (b100))
    have wrote : Stored (bytes s) (bytes s101) (voter a i+8) 8 (remap m a f (latest m a i)) := by
      unfold bytes;rw [b101];exact write
    simp only [ite_eq_left valid]
    refine ⟨s101,⟨h101,
      ((w101 19).trans (((w100 19 (by decide) (by decide)).trans (((w99 19 (by decide) (by decide)).trans (((w98 19).trans (((w97 19 (by decide) (by decide)).trans (((w95 19).trans (((w94 19 (by decide) (by decide)).trans (((w93 19).trans (g19)))))))))))))))),
      ((w101 21).trans (((w100 21 (by decide) (by decide)).trans (((w99 21 (by decide) (by decide)).trans (((w98 21).trans (((w97 21 (by decide) (by decide)).trans (k21_s95)))))))))),
      ((w101 20).trans (((w100 20 (by decide) (by decide)).trans (((w99 20 (by decide) (by decide)).trans (((w98 20).trans (((w97 20 (by decide) (by decide)).trans (k20_s95)))))))))),
      ((w101 25).trans (((w100 25 (by decide) (by decide)).trans (((w99 25 (by decide) (by decide)).trans (((w98 25).trans (((w97 25 (by decide) (by decide)).trans (((w95 25).trans (((w94 25 (by decide) (by decide)).trans (((w93 25).trans (g25)))))))))))))))),
      ((w101 9).trans (((w100 9 (by decide) (by decide)).trans (g99v)))),
      ((w101 10).trans (g100v))⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left valid];exact (((((((l93.join l94).join l95).join l97).join l98).join l99).join l100).join l101)
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left valid]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed v.toRead
        | with_reducible exact readAllowed cellR
        | with_reducible exact writeAllowed v
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left valid,List.length_cons,List.length_nil];decide
    · exact keepBytes v wrote
  · rw [ite_eq_left (Nat.le_of_not_lt valid)] at h95
    obtain ⟨s99,h99,l99,v99,w99,m99⟩ := op99 ha h95
    have g99v : get s99 9 = addr (voter a (i+1)) := by
      rw [v99,k9_s95,voterNext]
    have b99 : s99.mem = s.mem := ((m99).trans (b95))
    obtain ⟨s100,h100,l100,v100,w100,m100⟩ := op100 ha h99
    have g100v : get s100 10 = addr (a.validators-(i+1)) := by
      rw [v100,((w99 10 (by decide) (by decide)).trans (k10_s95)),voteDec hi]
    have b100 : s100.mem = s.mem := ((m100).trans (b99))
    obtain ⟨s101,h101,l101,w101,m101⟩ := op101 ha h100
    have b101 : s101.mem = s.mem := ((m101).trans (b100))
    simp only [ite_eq_right valid]
    refine ⟨s101,⟨h101,
      ((w101 19).trans (((w100 19 (by decide) (by decide)).trans (((w99 19 (by decide) (by decide)).trans (((w95 19).trans (((w94 19 (by decide) (by decide)).trans (((w93 19).trans (g19)))))))))))),
      ((w101 21).trans (((w100 21 (by decide) (by decide)).trans (((w99 21 (by decide) (by decide)).trans (k21_s95)))))),
      ((w101 20).trans (((w100 20 (by decide) (by decide)).trans (((w99 20 (by decide) (by decide)).trans (k20_s95)))))),
      ((w101 25).trans (((w100 25 (by decide) (by decide)).trans (((w99 25 (by decide) (by decide)).trans (((w95 25).trans (((w94 25 (by decide) (by decide)).trans (((w93 25).trans (g25)))))))))))),
      ((w101 9).trans (((w100 9 (by decide) (by decide)).trans (g99v)))),
      ((w101 10).trans (g100v))⟩,?_,by unfold bytes;rw [b101]⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right valid];exact (((((l93.join l94).join l95).join l99).join l100).join l101)
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right valid]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed v.toRead
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right valid,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b101]

end Lantern.Proofs.ARM64.StorePrune
