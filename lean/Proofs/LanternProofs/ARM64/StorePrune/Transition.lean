import LanternProofs.ARM64.StorePrune.TransitionOps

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


theorem runBeginCopy {f : Nat} (ha : Admitted e m a) (start : (backend e m a).marking f a.blocks s) :
    ∃ t, (backend e m a).copying f f t ∧ Block e a s t [.beginCopy] 3 ∧ bytes t = bytes s := by
  obtain ⟨h,g19,g21,g20,g23,g26,g22,g24,g25⟩ := start
  obtain ⟨s40,h40,l40,w40,m40⟩ := op40 ha h (True) (by
    rw [g21,g24];exact iff_true_intro (Nat.le_refl _))
  have b40 : s40.mem = s.mem := m40
  rw [ite_true] at h40
  obtain ⟨s60,h60,l60,v60,w60,m60⟩ := op60 ha h40
  have g60v : get s60 24 = addr (f) := by
    rw [v60,((w40 22).trans (g22))]
  have b60 : s60.mem = s.mem := ((m60).trans (b40))
  refine ⟨s60,⟨h60,
    ((w60 19 (by decide) (by decide)).trans (((w40 19).trans (g19)))),
    ((w60 21 (by decide) (by decide)).trans (((w40 21).trans (g21)))),
    ((w60 20 (by decide) (by decide)).trans (((w40 20).trans (g20)))),
    ((w60 23 (by decide) (by decide)).trans (((w40 23).trans (g23)))),
    ((w60 26 (by decide) (by decide)).trans (((w40 26).trans (g26)))),
    ((w60 22 (by decide) (by decide)).trans (((w40 22).trans (g22)))),
    g60v,
    ((w60 25 (by decide) (by decide)).trans (((w40 25).trans (g25))))⟩,?_,by unfold bytes;rw [b60]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (l40.join l60)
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
  · intro x _;unfold bytes;rw [b60]

theorem runBeginVotes {f : Nat} (ha : Admitted e m a) (he : Entry m a)
    (start : (backend e m a).copying f a.blocks s) (inv : Rows m (bytes s) a f a.blocks) :
    ∃ t, (backend e m a).voting f 0 t ∧ Block e a s t [.beginVotes] 6 ∧ bytes t = bytes s := by
  have hdr (p : Nat) (lim : p+8 ≤ 2224) :
      u64At (bytes s) (a.store+p) = u64At m (a.store+p) := by
    have sz := extent he
    apply wordEq (by unfold Fits;omega)
    intro q hq
    apply inv.outside
    · unfold Within at *;omega
    · unfold Within base at *;rw [show fixed = 2224 by rfl];omega
  have ro : Read a (a.store+280) := headerRead he (by decide) (by decide)
  have rn : Read a (a.store+288) := headerRead he (by decide) (by decide)
  have vo := (hdr 280 (by decide)).trans he.offset
  have vn := (hdr 288 (by decide)).trans he.votes
  unfold bytes at vo vn
  obtain ⟨h,g19,g21,g20,g23,g26,g22,g24,g25⟩ := start
  obtain ⟨s61,h61,l61,w61,m61⟩ := op61 ha h (True) (by
    rw [g21,g24];exact iff_true_intro (Nat.le_refl _))
  have b61 : s61.mem = s.mem := m61
  rw [ite_true] at h61
  obtain ⟨s90,h90,l90,v90,w90,m90⟩ := op90 ha h61 ro (by rw [((w61 19).trans (g19))];exact addAddr _ 280)
  have g90v : get s90 9 = addr (a.valOffset) := by
    rw [v90,b61,vo]
  have b90 : s90.mem = s.mem := ((m90).trans (b61))
  obtain ⟨s91,h91,l91,v91,w91,m91⟩ := op91 ha h90 rn (by rw [((w90 19 (by decide) (by decide)).trans (((w61 19).trans (g19))))];exact addAddr _ 288)
  have g91v : get s91 10 = addr (a.validators) := by
    rw [v91,b90,vn]
  have b91 : s91.mem = s.mem := ((m91).trans (b90))
  obtain ⟨s92,h92,l92,v92,w92,m92⟩ := op92 ha h91
  have g92v : get s92 9 = addr (a.store+a.valOffset) := by
    rw [v92,((w91 19 (by decide) (by decide)).trans (((w90 19 (by decide) (by decide)).trans (((w61 19).trans (g19)))))),((w91 9 (by decide) (by decide)).trans (g90v)),addAddr]
  have b92 : s92.mem = s.mem := ((m92).trans (b91))
  refine ⟨s92,⟨h92,
    ((w92 19 (by decide) (by decide)).trans (((w91 19 (by decide) (by decide)).trans (((w90 19 (by decide) (by decide)).trans (((w61 19).trans (g19)))))))),
    ((w92 21 (by decide) (by decide)).trans (((w91 21 (by decide) (by decide)).trans (((w90 21 (by decide) (by decide)).trans (((w61 21).trans (g21)))))))),
    ((w92 20 (by decide) (by decide)).trans (((w91 20 (by decide) (by decide)).trans (((w90 20 (by decide) (by decide)).trans (((w61 20).trans (g20)))))))),
    ((w92 25 (by decide) (by decide)).trans (((w91 25 (by decide) (by decide)).trans (((w90 25 (by decide) (by decide)).trans (((w61 25).trans (g25)))))))),
    g92v,
    ((w92 10 (by decide) (by decide)).trans (g91v))⟩,?_,by unfold bytes;rw [b92]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (((l61.join l90).join l91).join l92)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact readAllowed ro
      | with_reducible exact readAllowed rn
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b92]

end Lantern.Proofs.ARM64.StorePrune
