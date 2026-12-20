import LanternProofs.ARM64.StorePrune.Piece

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


theorem runPositions {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hf : f ≤ i) (hi : i < a.blocks) (start : (backend e m a).copying f i s)
    (inv : Rows m (bytes s) a f i) (live : keep m a f i) :
    ∃ t, Linked e m a f i (rank m a f i) t ∧
      Piece e a s t ([ev e 61, ev e 62, ev e 63 (rd (cell a i) 8), ev e 64, ev e 65, ev e 66, ev e 67, ev e 68, ev e 69, ev e 70] ++ (if i = f then [] else [ev e 71 (rd (row a i+80) 8), ev e 72 (rd (cell a (parent m a i)) 8)])) 16 ∧ bytes t = bytes s := by
  obtain ⟨h,g19,g21,g20,g23,g26,g22,g24,g25⟩ := start
  obtain ⟨s61,h61,l61,w61,m61⟩ := op61 ha h (False) (by
    rw [g21,g24,asNat (blocksFit he),asNat (Nat.lt_trans hi (blocksFit he))];exact iff_false_intro (Nat.not_le.mpr hi))
  have b61 : s61.mem = s.mem := m61
  rw [ite_false] at h61
  have read := (cellWrite he ok hi).toRead
  have val := inv.entries i hi
  rw [remap,ite_eq_left hi,ite_eq_left live] at val
  unfold bytes at val
  obtain ⟨s63,h63,l63,v63,w63,m63⟩ := op63 ha h61 read (by rw [((w61 20).trans (g20)),((w61 24).trans (g24))];exact cellShift _ _)
  have g63v : get s63 9 = addr (rank m a f i) := by
    rw [v63,b61,val]
  have b63 : s63.mem = s.mem := ((m63).trans (b61))
  have sm : rank m a f i < missing := Nat.lt_of_le_of_lt (rank_le _ _ _ _) (Nat.lt_trans hi (counts he).1)
  obtain ⟨s64,h64,l64,w64,m64⟩ := op64 ha h63 (False) (by
    rw [g63v];exact iff_false_intro (fun bad => Nat.ne_of_lt sm ((addrEq (x:=rank m a f i) (p:=missing) (Nat.lt_trans sm (by decide)) (by decide)).mp bad)))
  have b64 : s64.mem = s.mem := ((m64).trans (b63))
  rw [ite_false] at h64
  have k19_s64 := ((w64 19).trans (((w63 19 (by decide) (by decide)).trans (((w61 19).trans (g19))))))
  have k21_s64 := ((w64 21).trans (((w63 21 (by decide) (by decide)).trans (((w61 21).trans (g21))))))
  have k20_s64 := ((w64 20).trans (((w63 20 (by decide) (by decide)).trans (((w61 20).trans (g20))))))
  have k23_s64 := ((w64 23).trans (((w63 23 (by decide) (by decide)).trans (((w61 23).trans (g23))))))
  have k26_s64 := ((w64 26).trans (((w63 26 (by decide) (by decide)).trans (((w61 26).trans (g26))))))
  have k22_s64 := ((w64 22).trans (((w63 22 (by decide) (by decide)).trans (((w61 22).trans (g22))))))
  have k24_s64 := ((w64 24).trans (((w63 24 (by decide) (by decide)).trans (((w61 24).trans (g24))))))
  have k25_s64 := ((w64 25).trans (((w63 25 (by decide) (by decide)).trans (((w61 25).trans (g25))))))
  obtain ⟨s66,h66,l66,v66,w66,m66⟩ := op66 ha h64
  have g66v : get s66 10 = addr (row a (i)) := by
    rw [v66,k23_s64,k24_s64,k26_s64,multAddr,addAddr,row]
  have b66 : s66.mem = s.mem := ((m66).trans (b64))
  obtain ⟨s67,h67,l67,v67,w67,m67⟩ := op67 ha h66
  have g67v : get s67 11 = addr (row a (rank m a f i)) := by
    rw [v67,((w66 23 (by decide) (by decide)).trans (k23_s64)),((w66 9 (by decide) (by decide)).trans (((w64 9).trans (g63v)))),((w66 26 (by decide) (by decide)).trans (k26_s64)),multAddr,addAddr,row]
  have b67 : s67.mem = s.mem := ((m67).trans (b66))
  obtain ⟨s68,h68,l68,v68,w68,m68⟩ := op68 ha h67
  have b68 : s68.mem = s.mem := ((m68).trans (b67))
  have lt := Nat.lt_trans hi (blocksFit he)
  obtain ⟨s69,h69,l69,w69,m69⟩ := op69 ha h68 (i = f) (by
    rw [((w68 24 (by decide) (by decide)).trans (((w67 24 (by decide) (by decide)).trans (((w66 24 (by decide) (by decide)).trans (k24_s64)))))),((w68 22 (by decide) (by decide)).trans (((w67 22 (by decide) (by decide)).trans (((w66 22 (by decide) (by decide)).trans (k22_s64))))))];exact addrEq lt (Nat.lt_of_le_of_lt hf lt))
  have b69 : s69.mem = s.mem := ((m69).trans (b68))
  by_cases same : i = f
  · rw [ite_eq_left same] at h69
    have parentReg : get s69 13 = addr (parentIndex m a f i) := by
      rw [parentIndex,ite_eq_left same];exact ((w69 13).trans (v68))
    refine ⟨s69,⟨h69,
      ((w69 19).trans (((w68 19 (by decide) (by decide)).trans (((w67 19 (by decide) (by decide)).trans (((w66 19 (by decide) (by decide)).trans (k19_s64)))))))),
      ((w69 21).trans (((w68 21 (by decide) (by decide)).trans (((w67 21 (by decide) (by decide)).trans (((w66 21 (by decide) (by decide)).trans (k21_s64)))))))),
      ((w69 20).trans (((w68 20 (by decide) (by decide)).trans (((w67 20 (by decide) (by decide)).trans (((w66 20 (by decide) (by decide)).trans (k20_s64)))))))),
      ((w69 23).trans (((w68 23 (by decide) (by decide)).trans (((w67 23 (by decide) (by decide)).trans (((w66 23 (by decide) (by decide)).trans (k23_s64)))))))),
      ((w69 26).trans (((w68 26 (by decide) (by decide)).trans (((w67 26 (by decide) (by decide)).trans (((w66 26 (by decide) (by decide)).trans (k26_s64)))))))),
      ((w69 22).trans (((w68 22 (by decide) (by decide)).trans (((w67 22 (by decide) (by decide)).trans (((w66 22 (by decide) (by decide)).trans (k22_s64)))))))),
      ((w69 24).trans (((w68 24 (by decide) (by decide)).trans (((w67 24 (by decide) (by decide)).trans (((w66 24 (by decide) (by decide)).trans (k24_s64)))))))),
      ((w69 25).trans (((w68 25 (by decide) (by decide)).trans (((w67 25 (by decide) (by decide)).trans (((w66 25 (by decide) (by decide)).trans (k25_s64)))))))),
      ((w69 11).trans (((w68 11 (by decide) (by decide)).trans (g67v)))),
      parentReg,
      ((w69 10).trans (((w68 10 (by decide) (by decide)).trans (((w67 10 (by decide) (by decide)).trans (g66v))))))⟩,?_,by unfold bytes;rw [b69]⟩
    constructor
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left same];exact (l61.join (l63.join (l64.join (l66.join (l67.join (l68.join l69))))))
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left same]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed read
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left same,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b69]
  rw [ite_eq_right same] at h69
  have pi := (parentLive he hi same live).2.1
  have rp : Read a (row a i+80) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have pr := (cellWrite he ok (Nat.lt_trans pi hi)).toRead
  have parentWord : u64At (bytes s) (row a i+80) = parent m a i :=
    Rows.read he inv hi (by decide) (Nat.le_trans (by decide) (stride_bounds _).1)
  have mapped := inv.entries _ (Nat.lt_trans pi hi)
  unfold bytes at parentWord mapped
  obtain ⟨s71,h71,l71,v71,w71,m71⟩ := op71 ha h69 rp (by rw [((w69 10).trans (((w68 10 (by decide) (by decide)).trans (((w67 10 (by decide) (by decide)).trans (g66v))))))];exact addAddr _ 80)
  have g71v : get s71 12 = addr (parent m a i) := by
    rw [v71,b69,parentWord]
  have b71 : s71.mem = s.mem := ((m71).trans (b69))
  obtain ⟨s72,h72,l72,v72,w72,m72⟩ := op72 ha h71 pr (by rw [((w71 20 (by decide) (by decide)).trans (((w69 20).trans (((w68 20 (by decide) (by decide)).trans (((w67 20 (by decide) (by decide)).trans (((w66 20 (by decide) (by decide)).trans (k20_s64)))))))))),g71v];exact cellShift _ _)
  have g72v : get s72 13 = addr (remap m a f (parent m a i)) := by
    rw [v72,b71,mapped]
  have b72 : s72.mem = s.mem := ((m72).trans (b71))
  have parentReg : get s72 13 = addr (parentIndex m a f i) := by
    rw [parentIndex,ite_eq_right same];exact g72v
  refine ⟨s72,⟨h72,
    ((w72 19 (by decide) (by decide)).trans (((w71 19 (by decide) (by decide)).trans (((w69 19).trans (((w68 19 (by decide) (by decide)).trans (((w67 19 (by decide) (by decide)).trans (((w66 19 (by decide) (by decide)).trans (k19_s64)))))))))))),
    ((w72 21 (by decide) (by decide)).trans (((w71 21 (by decide) (by decide)).trans (((w69 21).trans (((w68 21 (by decide) (by decide)).trans (((w67 21 (by decide) (by decide)).trans (((w66 21 (by decide) (by decide)).trans (k21_s64)))))))))))),
    ((w72 20 (by decide) (by decide)).trans (((w71 20 (by decide) (by decide)).trans (((w69 20).trans (((w68 20 (by decide) (by decide)).trans (((w67 20 (by decide) (by decide)).trans (((w66 20 (by decide) (by decide)).trans (k20_s64)))))))))))),
    ((w72 23 (by decide) (by decide)).trans (((w71 23 (by decide) (by decide)).trans (((w69 23).trans (((w68 23 (by decide) (by decide)).trans (((w67 23 (by decide) (by decide)).trans (((w66 23 (by decide) (by decide)).trans (k23_s64)))))))))))),
    ((w72 26 (by decide) (by decide)).trans (((w71 26 (by decide) (by decide)).trans (((w69 26).trans (((w68 26 (by decide) (by decide)).trans (((w67 26 (by decide) (by decide)).trans (((w66 26 (by decide) (by decide)).trans (k26_s64)))))))))))),
    ((w72 22 (by decide) (by decide)).trans (((w71 22 (by decide) (by decide)).trans (((w69 22).trans (((w68 22 (by decide) (by decide)).trans (((w67 22 (by decide) (by decide)).trans (((w66 22 (by decide) (by decide)).trans (k22_s64)))))))))))),
    ((w72 24 (by decide) (by decide)).trans (((w71 24 (by decide) (by decide)).trans (((w69 24).trans (((w68 24 (by decide) (by decide)).trans (((w67 24 (by decide) (by decide)).trans (((w66 24 (by decide) (by decide)).trans (k24_s64)))))))))))),
    ((w72 25 (by decide) (by decide)).trans (((w71 25 (by decide) (by decide)).trans (((w69 25).trans (((w68 25 (by decide) (by decide)).trans (((w67 25 (by decide) (by decide)).trans (((w66 25 (by decide) (by decide)).trans (k25_s64)))))))))))),
    ((w72 11 (by decide) (by decide)).trans (((w71 11 (by decide) (by decide)).trans (((w69 11).trans (((w68 11 (by decide) (by decide)).trans (g67v)))))))),
    parentReg,
    ((w72 10 (by decide) (by decide)).trans (((w71 10 (by decide) (by decide)).trans (((w69 10).trans (((w68 10 (by decide) (by decide)).trans (((w67 10 (by decide) (by decide)).trans (g66v))))))))))⟩,?_,by unfold bytes;rw [b72]⟩
  constructor
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right same];exact (l61.join (l63.join (l64.join (l66.join (l67.join (l68.join (l69.join (l71.join l72))))))))
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right same]
    apply localSafe
    all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact readAllowed read
      | with_reducible exact readAllowed rp
      | with_reducible exact readAllowed pr
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right same,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b72]

end Lantern.Proofs.ARM64.StorePrune
