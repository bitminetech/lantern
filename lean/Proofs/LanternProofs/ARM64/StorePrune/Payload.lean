import LanternProofs.ARM64.StorePrune.Positions
import LanternProofs.StorePrune.Relocation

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


theorem runPayload {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (hj : j < a.blocks) (start : Linked e m a f i j s)
    (inv : Rows m (bytes s) a f i) :
    ∃ t, Paired e m a f i j t ∧ Piece e a s t ([ev e 73 (rd (row a i+264) 8), ev e 74, ev e 75] ++ (if payloadParent m a i = missing then [] else [ev e 76 (rd (cell a (payloadParent m a i)) 8)]) ++ [ev e 77, ev e 78]) 10 ∧ bytes t = bytes s := by
  have rp : Read a (row a i+264) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have payloadWord : u64At (bytes s) (row a i+264) = payloadParent m a i :=
    Rows.read he inv hi (by decide) (Nat.le_trans (by decide) (stride_bounds _).1)
  unfold bytes at payloadWord
  have fit : payloadParent m a i < 2^64 := GetCurrentStoreEpoch.u64At_lt _ _
  obtain ⟨h,g19,g21,g20,g23,g26,g22,g24,g25,g11,g13,g10⟩ := start
  obtain ⟨s73,h73,l73,v73,w73,m73⟩ := op73 ha h rp (by rw [g10];exact addAddr _ 264)
  have g73v : get s73 12 = addr (payloadParent m a i) := by
    rw [v73,payloadWord]
  have b73 : s73.mem = s.mem := m73
  obtain ⟨s74,h74,l74,w74,m74⟩ := op74 ha h73 (payloadParent m a i = missing) (by
    rw [g73v];exact addrEq fit (by decide))
  have b74 : s74.mem = s.mem := ((m74).trans (b73))
  by_cases miss : payloadParent m a i = missing
  · rw [ite_eq_left miss] at h74
    have fix : payloadIndex m a f i = payloadParent m a i := by
      rw [payloadIndex,miss,remap,ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt (counts he).1))]
    obtain ⟨s77,h77,l77,w77,m77⟩ := op77 ha h74 (i = j) (by
      rw [((w74 10).trans (((w73 10 (by decide) (by decide)).trans (g10)))),((w74 11).trans (((w73 11 (by decide) (by decide)).trans (g11))))];exact rowEq he hi hj)
    have b77 : s77.mem = s.mem := ((m77).trans (b74))
    refine ⟨s77,⟨h77,
      ((w77 19).trans (((w74 19).trans (((w73 19 (by decide) (by decide)).trans (g19)))))),
      ((w77 21).trans (((w74 21).trans (((w73 21 (by decide) (by decide)).trans (g21)))))),
      ((w77 20).trans (((w74 20).trans (((w73 20 (by decide) (by decide)).trans (g20)))))),
      ((w77 23).trans (((w74 23).trans (((w73 23 (by decide) (by decide)).trans (g23)))))),
      ((w77 26).trans (((w74 26).trans (((w73 26 (by decide) (by decide)).trans (g26)))))),
      ((w77 22).trans (((w74 22).trans (((w73 22 (by decide) (by decide)).trans (g22)))))),
      ((w77 24).trans (((w74 24).trans (((w73 24 (by decide) (by decide)).trans (g24)))))),
      ((w77 25).trans (((w74 25).trans (((w73 25 (by decide) (by decide)).trans (g25)))))),
      ((w77 11).trans (((w74 11).trans (((w73 11 (by decide) (by decide)).trans (g11)))))),
      ((w77 13).trans (((w74 13).trans (((w73 13 (by decide) (by decide)).trans (g13)))))),
      ((w77 12).trans (((((w74 12).trans (g73v))).trans (congrArg addr fix.symm)))),
      ((w77 10).trans (((w74 10).trans (((w73 10 (by decide) (by decide)).trans (g10))))))⟩,?_,by unfold bytes;rw [b77]⟩
    constructor
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left miss];exact (l73.join (l74.join l77))
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left miss]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed rp
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left miss,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b77]
  rw [ite_eq_right miss] at h74
  have pi := (he.links i hi).resolve_left miss
  have pr := (cellWrite he ok pi).toRead
  have mapped := inv.entries _ pi
  unfold bytes at mapped
  obtain ⟨s76,h76,l76,v76,w76,m76⟩ := op76 ha h74 pr (by rw [((w74 20).trans (((w73 20 (by decide) (by decide)).trans (g20)))),((w74 12).trans (g73v))];exact cellShift _ _)
  have g76v : get s76 12 = addr (remap m a f (payloadParent m a i)) := by
    rw [v76,b74,mapped]
  have b76 : s76.mem = s.mem := ((m76).trans (b74))
  obtain ⟨s77,h77,l77,w77,m77⟩ := op77 ha h76 (i = j) (by
    rw [((w76 10 (by decide) (by decide)).trans (((w74 10).trans (((w73 10 (by decide) (by decide)).trans (g10)))))),((w76 11 (by decide) (by decide)).trans (((w74 11).trans (((w73 11 (by decide) (by decide)).trans (g11))))))];exact rowEq he hi hj)
  have b77 : s77.mem = s.mem := ((m77).trans (b76))
  refine ⟨s77,⟨h77,
    ((w77 19).trans (((w76 19 (by decide) (by decide)).trans (((w74 19).trans (((w73 19 (by decide) (by decide)).trans (g19)))))))),
    ((w77 21).trans (((w76 21 (by decide) (by decide)).trans (((w74 21).trans (((w73 21 (by decide) (by decide)).trans (g21)))))))),
    ((w77 20).trans (((w76 20 (by decide) (by decide)).trans (((w74 20).trans (((w73 20 (by decide) (by decide)).trans (g20)))))))),
    ((w77 23).trans (((w76 23 (by decide) (by decide)).trans (((w74 23).trans (((w73 23 (by decide) (by decide)).trans (g23)))))))),
    ((w77 26).trans (((w76 26 (by decide) (by decide)).trans (((w74 26).trans (((w73 26 (by decide) (by decide)).trans (g26)))))))),
    ((w77 22).trans (((w76 22 (by decide) (by decide)).trans (((w74 22).trans (((w73 22 (by decide) (by decide)).trans (g22)))))))),
    ((w77 24).trans (((w76 24 (by decide) (by decide)).trans (((w74 24).trans (((w73 24 (by decide) (by decide)).trans (g24)))))))),
    ((w77 25).trans (((w76 25 (by decide) (by decide)).trans (((w74 25).trans (((w73 25 (by decide) (by decide)).trans (g25)))))))),
    ((w77 11).trans (((w76 11 (by decide) (by decide)).trans (((w74 11).trans (((w73 11 (by decide) (by decide)).trans (g11)))))))),
    ((w77 13).trans (((w76 13 (by decide) (by decide)).trans (((w74 13).trans (((w73 13 (by decide) (by decide)).trans (g13)))))))),
    ((w77 12).trans (g76v)),
    ((w77 10).trans (((w76 10 (by decide) (by decide)).trans (((w74 10).trans (((w73 10 (by decide) (by decide)).trans (g10))))))))⟩,?_,by unfold bytes;rw [b77]⟩
  constructor
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right miss];exact (l73.join (l74.join (l76.join l77)))
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right miss]
    apply localSafe
    all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact readAllowed rp
      | with_reducible exact readAllowed pr
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right miss,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b77]

end Lantern.Proofs.ARM64.StorePrune
