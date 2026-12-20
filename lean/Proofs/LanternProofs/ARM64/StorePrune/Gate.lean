import LanternProofs.ARM64.StorePrune.Branch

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


theorem runGate (ha : Admitted e m a) (he : Entry m a)
    (start : (backend e m a).start s) :
    ∃ t, (if required a ≤ a.room then (backend e m a).prepare t
        else (backend e m a).done .short t) ∧
      Block e a s t [.capacityTest] 16 ∧ Unchanged m (bytes t) a := by
  obtain ⟨h,g0,g1,mem⟩ := start
  have rc : Read a (a.store+272) := headerRead he (by decide) (by decide)
  have rs := scratchRead he
  have block : u64At (bytes s) (a.store+272) = a.blocks :=
    (mem.header he (by decide)).trans he.count
  have room := mem.room he
  unfold bytes at block room
  obtain ⟨s7,h7,l7,v7,w7,m7⟩ := op7 ha h
  have g7v : get s7 19 = addr (a.store) := by
    rw [v7,g0]
  have b7 : s7.mem = s.mem := m7
  obtain ⟨s8,h8,l8,v8,w8,m8⟩ := op8 ha h7 rc (by rw [g7v];exact (BitVec.ofNat_add ..).symm)
  have g8v : get s8 21 = addr (a.blocks) := by
    rw [v8,b7,block]
  have b8 : s8.mem = s.mem := ((m8).trans (b7))
  obtain ⟨s9,h9,l9,v9,w9,m9⟩ := op9 ha h8 rs (by rw [((w8 1 (by decide) (by decide)).trans (((w7 1 (by decide) (by decide)).trans (g1))))];exact BitVec.add_zero _)
  have g9v : get s9 9 = addr (a.room) := by
    rw [v9,b8,room]
  have b9 : s9.mem = s.mem := ((m9).trans (b8))
  obtain ⟨s10,h10,l10,v10,w10,m10⟩ := op10 ha h9
  have g10v : get s10 10 = addr (8*a.blocks) := by
    rw [v10,((w9 21 (by decide) (by decide)).trans (g8v)),prod8]
  have b10 : s10.mem = s.mem := ((m10).trans (b9))
  obtain ⟨s11,h11,l11,v11,w11,m11⟩ := op11 ha h10
  have b11 : s11.mem = s.mem := ((m11).trans (b10))
  obtain ⟨s12,h12,l12,v12,w12,m12⟩ := op12 ha h11
  have b12 : s12.mem = s.mem := ((m12).trans (b11))
  obtain ⟨s13,h13,l13,v13,w13,m13⟩ := op13 ha h12 v12
  have b13 : s13.mem = s.mem := ((m13).trans (b12))
  obtain ⟨s14,h14,l14,v14,w14,m14⟩ := op14 ha h13
  have b14 : s14.mem = s.mem := ((m14).trans (b13))
  have need : get s14 11 = addr (required a) := by
    rw [v14,((w13 11 (by decide) (by decide)).trans (((w12 11 (by decide) (by decide)).trans (v11)))),g10v,v13,BitVec.add_assoc];exact needSum a
  obtain ⟨u,hu,l,r,mu⟩ := op15 ha h14 (a.room < required a) (by
    rw [((w14 9 (by decide) (by decide)).trans (((w13 9 (by decide) (by decide)).trans (((w12 9 (by decide) (by decide)).trans (((w11 9 (by decide) (by decide)).trans (((w10 9 (by decide) (by decide)).trans (g9v)))))))))),need,asNat (counts he).2.2.2,asNat (counts he).2.1])
  have bm : u.mem = s.mem := mu.trans b14
  have limit : Block e a s u [.capacityTest] 16 → Unchanged m (bytes u) a := by
    intro _;unfold bytes;rw [bm];exact mem
  by_cases ok : required a ≤ a.room
  · rw [ite_eq_right (Nat.not_lt.mpr ok)] at hu
    simp only [ite_eq_left ok]
    refine ⟨u,⟨hu,((r 19).trans (((w14 19 (by decide) (by decide)).trans (((w13 19 (by decide) (by decide)).trans (((w12 19 (by decide) (by decide)).trans (((w11 19 (by decide) (by decide)).trans (((w10 19 (by decide) (by decide)).trans (((w9 19 (by decide) (by decide)).trans (((w8 19 (by decide) (by decide)).trans (g7v)))))))))))))))),
        ((r 21).trans (((w14 21 (by decide) (by decide)).trans (((w13 21 (by decide) (by decide)).trans (((w12 21 (by decide) (by decide)).trans (((w11 21 (by decide) (by decide)).trans (((w10 21 (by decide) (by decide)).trans (((w9 21 (by decide) (by decide)).trans (g8v)))))))))))))),
        ((r 1).trans (((w14 1 (by decide) (by decide)).trans (((w13 1 (by decide) (by decide)).trans (((w12 1 (by decide) (by decide)).trans (((w11 1 (by decide) (by decide)).trans (((w10 1 (by decide) (by decide)).trans (((w9 1 (by decide) (by decide)).trans (((w8 1 (by decide) (by decide)).trans (((w7 1 (by decide) (by decide)).trans (g1)))))))))))))))))),
        ((r 9).trans (((w14 9 (by decide) (by decide)).trans (((w13 9 (by decide) (by decide)).trans (((w12 9 (by decide) (by decide)).trans (((w11 9 (by decide) (by decide)).trans (((w10 9 (by decide) (by decide)).trans (g9v)))))))))))),
        ((r 10).trans (((w14 10 (by decide) (by decide)).trans (((w13 10 (by decide) (by decide)).trans (((w12 10 (by decide) (by decide)).trans (((w11 10 (by decide) (by decide)).trans (g10v))))))))))⟩,?_⟩
    suffices w : Block e a s u [.capacityTest] 16 from ⟨w,limit w⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left ok];exact ((((((((l7.join l8).join l9).join l10).join l11).join l12).join l13).join l14).join l)
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left ok]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed rc
        | with_reducible exact readAllowed rs
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left ok,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [bm]
  · rw [ite_eq_left (Nat.lt_of_not_ge ok)] at hu
    simp only [ite_eq_right ok]
    obtain ⟨t,ht,lt,val,_,mt⟩ := op119 ha hu
    have endMem : t.mem = s.mem := mt.trans bm
    refine ⟨t,⟨ht,val⟩,?_,by unfold bytes;rw [endMem];exact mem⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right ok];exact ((((((((l7.join l8).join l9).join l10).join l11).join l12).join l13).join l14).join l).join lt
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right ok]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed rc
        | with_reducible exact readAllowed rs
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right ok,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [endMem]

end Lantern.Proofs.ARM64.StorePrune
