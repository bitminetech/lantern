import LanternProofs.ARM64.StorePrune.PrepareOps
import LanternProofs.StorePrune.Address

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


theorem runPrepare (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (start : (backend e m a).prepare s) (mem : Unchanged m (bytes s) a) :
    ∃ t, (backend e m a).scan a.blocks t ∧ Block e a s t [.prepare] 20 ∧ bytes t = bytes s := by
  obtain ⟨h,g19,g21,g1,g9,g10⟩ := start
  have rc264 : Read a (a.store+264) := headerRead he (by decide) (by decide)
  have rd264 : u64At (bytes s) (a.store+264) = fixed :=
    (mem.header he (by decide)).trans he.start
  have rc72 : Read a (a.store+72) := headerRead he (by decide) (by decide)
  have rd72 : u64At (bytes s) (a.store+72) = u64At m (a.store+72) :=
    mem.header he (by decide)
  have rc80 : Read a (a.store+80) := headerRead he (by decide) (by decide)
  have rd80 : u64At (bytes s) (a.store+80) = u64At m (a.store+80) :=
    mem.header he (by decide)
  have rc88 : Read a (a.store+88) := headerRead he (by decide) (by decide)
  have rd88 : u64At (bytes s) (a.store+88) = u64At m (a.store+88) :=
    mem.header he (by decide)
  have rc96 : Read a (a.store+96) := headerRead he (by decide) (by decide)
  have rd96 : u64At (bytes s) (a.store+96) = u64At m (a.store+96) :=
    mem.header he (by decide)
  unfold bytes at rd264 rd72 rd80 rd88 rd96
  obtain ⟨s17,h17,l17,v17,w17,m17⟩ := op17 ha h
  have g17v : get s17 9 = addr (boundary a) := by
    rw [v17,g9,maskRoom he]
  have b17 : s17.mem = s.mem := m17
  obtain ⟨s18,h18,l18,v18,w18,m18⟩ := op18 ha h17
  have g18v : get s18 9 = addr (boundary a - 8*a.blocks) := by
    rw [v18,g17v,((w17 10 (by decide) (by decide)).trans (g10)),BitVec.ofNat_sub_ofNat_of_le _ _ (by have := (counts he).2.2.2;unfold required at ok;omega) (by unfold boundary;unfold required at ok;omega)]
  have b18 : s18.mem = s.mem := ((m18).trans (b17))
  obtain ⟨s19,h19,l19,v19,w19,m19⟩ := op19 ha h18
  have g19v : get s19 20 = addr (table a) := by
    rw [v19,((w18 1 (by decide) (by decide)).trans (((w17 1 (by decide) (by decide)).trans (g1)))),g18v,addAddr,← (tableBounds he ok).2.2.2.2]
  have b19 : s19.mem = s.mem := ((m19).trans (b18))
  obtain ⟨s20,h20,l20,v20,w20,m20⟩ := op20 ha h19 rc264 (by rw [((w19 19 (by decide) (by decide)).trans (((w18 19 (by decide) (by decide)).trans (((w17 19 (by decide) (by decide)).trans (g19))))))];exact addAddr _ 264)
  have g20v : get s20 23 = addr (fixed) := by
    rw [v20,b19,rd264]
  have b20 : s20.mem = s.mem := ((m20).trans (b19))
  obtain ⟨s21,h21,l21,v21,w21,m21⟩ := op21 ha h20
  have g21v : get s21 23 = addr (base a) := by
    rw [v21,g20v,((w20 19 (by decide) (by decide)).trans (((w19 19 (by decide) (by decide)).trans (((w18 19 (by decide) (by decide)).trans (((w17 19 (by decide) (by decide)).trans (g19)))))))),addAddr,base]
  have b21 : s21.mem = s.mem := ((m21).trans (b20))
  obtain ⟨s22,h22,l22,v22,w22,m22⟩ := op22 ha h21
  have b22 : s22.mem = s.mem := ((m22).trans (b21))
  have strideReg : get s22 26 = addr (stride a.preset) := by
    rw [v22,ha.preset];cases a.preset <;> rfl
  obtain ⟨s23,h23,l23,v23,w23,m23⟩ := op23 ha h22
  have g23v : get s23 9 = addr (a.store+72) := by
    rw [v23,((w22 19 (by decide) (by decide)).trans (((w21 19 (by decide) (by decide)).trans (((w20 19 (by decide) (by decide)).trans (((w19 19 (by decide) (by decide)).trans (((w18 19 (by decide) (by decide)).trans (((w17 19 (by decide) (by decide)).trans (g19))))))))))))];exact addAddr _ 72
  have b23 : s23.mem = s.mem := ((m23).trans (b22))
  obtain ⟨s24,r24,l24,v24x,v24y,w24,m24,sp24⟩ := readPair ha h23.ready (by decide) h23.sp 10 11 9 0
    (by decide) (by decide) (by decide) (by unfold inst;cases e.pr <;> rfl) (p:=a.store+72)
    (by rw [g23v];exact addAddr _ _) rc72 rc80
  have h24 := h23.change r24 m24 sp24 (w24 18 (by decide) (by decide) (by decide))
  have a24x : get s24 10 = addr (u64At m (a.store+72)) := by
    rw [v24x,b23,rd72]
  have a24y : get s24 11 = addr (u64At m (a.store+80)) := by
    rw [v24y,b23,rd80]
  have b24 : s24.mem = s.mem := m24.trans b23
  obtain ⟨s25,r25,l25,v25x,v25y,w25,m25,sp25⟩ := readPair ha h24.ready (by decide) h24.sp 12 13 9 16
    (by decide) (by decide) (by decide) (by unfold inst;cases e.pr <;> rfl) (p:=a.store+88)
    (by rw [((w24 9 (by decide) (by decide) (by decide)).trans (g23v))];exact addAddr _ _) rc88 rc96
  have h25 := h24.change r25 m25 sp25 (w25 18 (by decide) (by decide) (by decide))
  have a25x : get s25 12 = addr (u64At m (a.store+88)) := by
    rw [v25x,b24,rd88]
  have a25y : get s25 13 = addr (u64At m (a.store+96)) := by
    rw [v25y,b24,rd96]
  have b25 : s25.mem = s.mem := m25.trans b24
  obtain ⟨s26,h26,l26,v26,w26,m26⟩ := op26 ha h25
  have g26v : get s26 22 = addr (a.blocks) := by
    rw [v26,((w25 21 (by decide) (by decide) (by decide)).trans (((w24 21 (by decide) (by decide) (by decide)).trans (((w23 21 (by decide) (by decide)).trans (((w22 21 (by decide) (by decide)).trans (((w21 21 (by decide) (by decide)).trans (((w20 21 (by decide) (by decide)).trans (((w19 21 (by decide) (by decide)).trans (((w18 21 (by decide) (by decide)).trans (((w17 21 (by decide) (by decide)).trans (g21))))))))))))))))))]
  have b26 : s26.mem = s.mem := ((m26).trans (b25))
  refine ⟨s26,⟨h26,
    ((w26 19 (by decide) (by decide)).trans (((w25 19 (by decide) (by decide) (by decide)).trans (((w24 19 (by decide) (by decide) (by decide)).trans (((w23 19 (by decide) (by decide)).trans (((w22 19 (by decide) (by decide)).trans (((w21 19 (by decide) (by decide)).trans (((w20 19 (by decide) (by decide)).trans (((w19 19 (by decide) (by decide)).trans (((w18 19 (by decide) (by decide)).trans (((w17 19 (by decide) (by decide)).trans (g19)))))))))))))))))))),
    ((w26 21 (by decide) (by decide)).trans (((w25 21 (by decide) (by decide) (by decide)).trans (((w24 21 (by decide) (by decide) (by decide)).trans (((w23 21 (by decide) (by decide)).trans (((w22 21 (by decide) (by decide)).trans (((w21 21 (by decide) (by decide)).trans (((w20 21 (by decide) (by decide)).trans (((w19 21 (by decide) (by decide)).trans (((w18 21 (by decide) (by decide)).trans (((w17 21 (by decide) (by decide)).trans (g21)))))))))))))))))))),
    ((w26 20 (by decide) (by decide)).trans (((w25 20 (by decide) (by decide) (by decide)).trans (((w24 20 (by decide) (by decide) (by decide)).trans (((w23 20 (by decide) (by decide)).trans (((w22 20 (by decide) (by decide)).trans (((w21 20 (by decide) (by decide)).trans (((w20 20 (by decide) (by decide)).trans (g19v)))))))))))))),
    ((w26 23 (by decide) (by decide)).trans (((w25 23 (by decide) (by decide) (by decide)).trans (((w24 23 (by decide) (by decide) (by decide)).trans (((w23 23 (by decide) (by decide)).trans (((w22 23 (by decide) (by decide)).trans (g21v)))))))))),
    ((w26 26 (by decide) (by decide)).trans (((w25 26 (by decide) (by decide) (by decide)).trans (((w24 26 (by decide) (by decide) (by decide)).trans (((w23 26 (by decide) (by decide)).trans (strideReg)))))))),
    g26v,
    ((w26 10 (by decide) (by decide)).trans (((w25 10 (by decide) (by decide) (by decide)).trans (a24x)))),
    ((w26 11 (by decide) (by decide)).trans (((w25 11 (by decide) (by decide) (by decide)).trans (a24y)))),
    ((w26 12 (by decide) (by decide)).trans (a25x)),
    ((w26 13 (by decide) (by decide)).trans (a25y))⟩,?_,by unfold bytes;rw [b26]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (((((((((l17.join l18).join l19).join l20).join l21).join l22).join l23).join l24).join l25).join l26)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact readAllowed rc264
      | with_reducible exact readAllowed rc72
      | with_reducible exact readAllowed rc80
      | with_reducible exact readAllowed rc88
      | with_reducible exact readAllowed rc96
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b26]

end Lantern.Proofs.ARM64.StorePrune
