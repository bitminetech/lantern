import LanternProofs.ARM64.StorePrune.WordOps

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


def Remaining (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j k n : Nat) (s : State) :=
  if n = 0 then Fixed e m a f i j s else Cursor e m a f i j k n s

theorem runWord {f : Nat} {b : Lantern.Reference.Memory}
    (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (lt : j < i) (size : k+(n+1) = stride a.preset/8)
    (start : Cursor e m a f i j k (n+1) s) (inv : Lantern.Reference.StorePrune.Prefix b (bytes s) a i j (8 * k)) :
    ∃ t, Remaining e m a f i j (k+1) n t ∧ Piece e a s t ([ev e 82 (rd (row a i+8 * k) 8), ev e 83 (wr (row a j+8 * k) 8), ev e 84, ev e 85]) 6 ∧
      Lantern.Reference.StorePrune.Prefix b (bytes t) a i j (8 * (k+1)) := by
  have sz := wordsFit a
  have lim : 8 * k + 8 ≤ stride a.preset := by omega
  have al : 8 * k % 8 = 0 := by omega
  have rp := nodeRead he hi lim al
  have wp := nodeWrite he ok (Nat.lt_trans lt hi) lim al
  obtain ⟨h,g19,g21,g20,g23,g26,g22,g24,g25,g11,g13,g12,g15,g16,g14⟩ := start
  obtain ⟨u,hu,l1,x,v,g,mu⟩ := op82 ha h rp g15
  obtain ⟨c,hc,l2,y,r,w⟩ := op83 ha hu wp ((g 16 (by decide) (by decide)).trans g16)
    (GetCurrentStoreEpoch.u64At_lt _ _) v
  have cnt : get c 14 = addr (n+1) := (r 14 (by decide)).trans ((g 14 (by decide) (by decide)).trans g14)
  obtain ⟨t,ht,l3,z,d,mt⟩ := op84 ha hc (n ≠ 0) (by
    rw [cnt];exact not_congr ((addrEq (x:=n+1) (p:=1) (by omega) (by decide)).trans (by omega)))
  have wrote : Stored (bytes s) (bytes t) (row a j+8 * k) 8 (u64At (bytes s) (row a i+8 * k)) := by
    unfold bytes at w ⊢;rw [mu] at w;rw [mt];exact w
  refine ⟨t,?_,?_,?_⟩
  · unfold Remaining
    by_cases zero : n = 0
    · rw [ite_eq_left zero]
      rw [ite_eq_right (not_not_intro zero)] at ht
      exact ⟨ht,
        ((d 19 (by decide)).trans (((r 19 (by decide)).trans (((g 19 (by decide) (by decide)).trans (g19)))))),
        ((d 21 (by decide)).trans (((r 21 (by decide)).trans (((g 21 (by decide) (by decide)).trans (g21)))))),
        ((d 20 (by decide)).trans (((r 20 (by decide)).trans (((g 20 (by decide) (by decide)).trans (g20)))))),
        ((d 23 (by decide)).trans (((r 23 (by decide)).trans (((g 23 (by decide) (by decide)).trans (g23)))))),
        ((d 26 (by decide)).trans (((r 26 (by decide)).trans (((g 26 (by decide) (by decide)).trans (g26)))))),
        ((d 22 (by decide)).trans (((r 22 (by decide)).trans (((g 22 (by decide) (by decide)).trans (g22)))))),
        ((d 24 (by decide)).trans (((r 24 (by decide)).trans (((g 24 (by decide) (by decide)).trans (g24)))))),
        ((d 25 (by decide)).trans (((r 25 (by decide)).trans (((g 25 (by decide) (by decide)).trans (g25)))))),
        ((d 11 (by decide)).trans (((r 11 (by decide)).trans (((g 11 (by decide) (by decide)).trans (g11)))))),
        ((d 13 (by decide)).trans (((r 13 (by decide)).trans (((g 13 (by decide) (by decide)).trans (g13)))))),
        ((d 12 (by decide)).trans (((r 12 (by decide)).trans (((g 12 (by decide) (by decide)).trans (g12))))))⟩
    · rw [ite_eq_right zero]
      rw [ite_eq_left zero] at ht
      exact ⟨ht,
        ((d 19 (by decide)).trans (((r 19 (by decide)).trans (((g 19 (by decide) (by decide)).trans (g19)))))),
        ((d 21 (by decide)).trans (((r 21 (by decide)).trans (((g 21 (by decide) (by decide)).trans (g21)))))),
        ((d 20 (by decide)).trans (((r 20 (by decide)).trans (((g 20 (by decide) (by decide)).trans (g20)))))),
        ((d 23 (by decide)).trans (((r 23 (by decide)).trans (((g 23 (by decide) (by decide)).trans (g23)))))),
        ((d 26 (by decide)).trans (((r 26 (by decide)).trans (((g 26 (by decide) (by decide)).trans (g26)))))),
        ((d 22 (by decide)).trans (((r 22 (by decide)).trans (((g 22 (by decide) (by decide)).trans (g22)))))),
        ((d 24 (by decide)).trans (((r 24 (by decide)).trans (((g 24 (by decide) (by decide)).trans (g24)))))),
        ((d 25 (by decide)).trans (((r 25 (by decide)).trans (((g 25 (by decide) (by decide)).trans (g25)))))),
        ((d 11 (by decide)).trans (((r 11 (by decide)).trans (((g 11 (by decide) (by decide)).trans (g11)))))),
        ((d 13 (by decide)).trans (((r 13 (by decide)).trans (((g 13 (by decide) (by decide)).trans (g13)))))),
        ((d 12 (by decide)).trans (((r 12 (by decide)).trans (((g 12 (by decide) (by decide)).trans (g12)))))),
        by rw [d 15 (by decide),r 15 (by decide),x,g15,wordNext],
        by rw [d 16 (by decide),y,g 16 (by decide) (by decide),g16,wordNext],
        by rw [z,cnt,prevIndex]⟩
  · constructor
    · exact (l1.join (l2.join l3))
    ·
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed rp
        | with_reducible exact writeAllowed wp
    · simp only [List.length_cons,List.length_nil];decide
    · exact keepBytes wp wrote
  · rw [show 8 * (k+1) = 8 * k + 8 by omega]
    exact Lantern.Reference.StorePrune.Prefix.append he hi lt al lim inv wrote

end Lantern.Proofs.ARM64.StorePrune
