import LanternProofs.ARM64.StorePrune.Compare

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
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem runMark {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hf : f < a.blocks) (hi : i < a.blocks) (start : (backend e m a).marking f i s)
    (inv : Mapping m (bytes s) a f i) :
    ∃ t, (backend e m a).marking f (i+1) t ∧ Block e a s t [mark m a f i] 25 ∧
      Stored (bytes s) (bytes t) (cell a i) 8 (remap m a f i) := by
  have ri := cellWrite he ok hi
  have lt := Nat.lt_trans hi (blocksFit he)
  have ft := Nat.lt_trans hf (blocksFit he)
  have bound := remapFit (f:=f) he hi
  obtain ⟨h,g19,g21,g20,g23,g26,g22,g24,g25⟩ := start
  obtain ⟨s40,h40,l40,w40,m40⟩ := op40 ha h (False) (by
    rw [g21,g24,asNat (blocksFit he),asNat (Nat.lt_trans hi (blocksFit he))];exact iff_false_intro (Nat.not_le.mpr hi))
  have b40 : s40.mem = s.mem := m40
  rw [ite_false] at h40
  obtain ⟨s42,h42,l42,v42,w42,m42⟩ := op42 ha h40
  have b42 : s42.mem = s.mem := ((m42).trans (b40))
  obtain ⟨s43,h43,l43,w43,m43,same⟩ := op43 ha h42 (i < f) (by
    rw [((w42 24 (by decide) (by decide)).trans (((w40 24).trans (g24)))),((w42 22 (by decide) (by decide)).trans (((w40 22).trans (g22)))),asNat lt,asNat ft])
  have b43 : s43.mem = s.mem := ((m43).trans (b42))
  by_cases early : i < f
  · rw [ite_eq_left early] at h43
    have live : keep m a f i = false := by
      exact earlier he hi early
    have k19_s43 := ((w43 19).trans (((w42 19 (by decide) (by decide)).trans (((w40 19).trans (g19))))))
    have k21_s43 := ((w43 21).trans (((w42 21 (by decide) (by decide)).trans (((w40 21).trans (g21))))))
    have k20_s43 := ((w43 20).trans (((w42 20 (by decide) (by decide)).trans (((w40 20).trans (g20))))))
    have k23_s43 := ((w43 23).trans (((w42 23 (by decide) (by decide)).trans (((w40 23).trans (g23))))))
    have k26_s43 := ((w43 26).trans (((w42 26 (by decide) (by decide)).trans (((w40 26).trans (g26))))))
    have k22_s43 := ((w43 22).trans (((w42 22 (by decide) (by decide)).trans (((w40 22).trans (g22))))))
    have k24_s43 := ((w43 24).trans (((w42 24 (by decide) (by decide)).trans (((w40 24).trans (g24))))))
    have k25_s43 := ((w43 25).trans (((w42 25 (by decide) (by decide)).trans (((w40 25).trans (g25))))))
    obtain ⟨s57,h57,l57,w57,write⟩ := op57 ha h43 ri (by rw [k20_s43,k24_s43];exact cellShift _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact ((w43 9).trans (v42)))
    unfold bytes at write;rw [b43] at write
    obtain ⟨s58,h58,l58,v58,w58,m58⟩ := op58 ha h57
    have g58v : get s58 24 = addr (i+1) := by
      rw [v58,((w57 24).trans (k24_s43)),incAddr]
    have b58 : s58.mem = s57.mem := m58
    obtain ⟨s59,h59,l59,w59,m59⟩ := op59 ha h58
    have b59 : s59.mem = s57.mem := ((m59).trans (b58))
    have nextRank : get s59 25 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w59 25).trans (((w58 25 (by decide) (by decide)).trans (((w57 25).trans (k25_s43))))))
    have wrote : Stored (bytes s) (bytes s59) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b59];exact write
    refine ⟨s59,⟨h59,
      ((w59 19).trans (((w58 19 (by decide) (by decide)).trans (((w57 19).trans (k19_s43)))))),
      ((w59 21).trans (((w58 21 (by decide) (by decide)).trans (((w57 21).trans (k21_s43)))))),
      ((w59 20).trans (((w58 20 (by decide) (by decide)).trans (((w57 20).trans (k20_s43)))))),
      ((w59 23).trans (((w58 23 (by decide) (by decide)).trans (((w57 23).trans (k23_s43)))))),
      ((w59 26).trans (((w58 26 (by decide) (by decide)).trans (((w57 26).trans (k26_s43)))))),
      ((w59 22).trans (((w58 22 (by decide) (by decide)).trans (((w57 22).trans (k22_s43)))))),
      ((w59 24).trans (g58v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_left early];exact (l40.join (l42.join (l43.join (l57.join (l58.join l59)))))
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_left early]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_left early,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right early] at h43
  obtain ⟨s45,h45,l45,w45,m45⟩ := op45 ha h43 (i = f) (by
    rw [same,((w42 24 (by decide) (by decide)).trans (((w40 24).trans (g24)))),((w42 22 (by decide) (by decide)).trans (((w40 22).trans (g22))))];exact addrEq lt ft)
  have b45 : s45.mem = s.mem := ((m45).trans (b43))
  by_cases eqf : i = f
  · rw [ite_eq_left eqf] at h45
    have live : keep m a f i = true := by
      rw [keep_step he hi,ite_eq_left eqf]
    have k19_s45 := ((w45 19).trans (((w43 19).trans (((w42 19 (by decide) (by decide)).trans (((w40 19).trans (g19))))))))
    have k21_s45 := ((w45 21).trans (((w43 21).trans (((w42 21 (by decide) (by decide)).trans (((w40 21).trans (g21))))))))
    have k20_s45 := ((w45 20).trans (((w43 20).trans (((w42 20 (by decide) (by decide)).trans (((w40 20).trans (g20))))))))
    have k23_s45 := ((w45 23).trans (((w43 23).trans (((w42 23 (by decide) (by decide)).trans (((w40 23).trans (g23))))))))
    have k26_s45 := ((w45 26).trans (((w43 26).trans (((w42 26 (by decide) (by decide)).trans (((w40 26).trans (g26))))))))
    have k22_s45 := ((w45 22).trans (((w43 22).trans (((w42 22 (by decide) (by decide)).trans (((w40 22).trans (g22))))))))
    have k24_s45 := ((w45 24).trans (((w43 24).trans (((w42 24 (by decide) (by decide)).trans (((w40 24).trans (g24))))))))
    have k25_s45 := ((w45 25).trans (((w43 25).trans (((w42 25 (by decide) (by decide)).trans (((w40 25).trans (g25))))))))
    obtain ⟨s55,h55,l55,v55,w55,m55⟩ := op55 ha h45
    have g55v : get s55 9 = addr (rank m a f i) := by
      rw [v55,k25_s45]
    have b55 : s55.mem = s.mem := ((m55).trans (b45))
    obtain ⟨s56,h56,l56,v56,w56,m56⟩ := op56 ha h55
    have g56v : get s56 25 = addr (rank m a f i+1) := by
      rw [v56,((w55 25 (by decide) (by decide)).trans (k25_s45)),incAddr]
    have b56 : s56.mem = s.mem := ((m56).trans (b55))
    obtain ⟨s57,h57,l57,w57,write⟩ := op57 ha h56 ri (by rw [((w56 20 (by decide) (by decide)).trans (((w55 20 (by decide) (by decide)).trans (k20_s45)))),((w56 24 (by decide) (by decide)).trans (((w55 24 (by decide) (by decide)).trans (k24_s45))))];exact cellShift _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact ((w56 9 (by decide) (by decide)).trans (g55v)))
    unfold bytes at write;rw [b56] at write
    obtain ⟨s58,h58,l58,v58,w58,m58⟩ := op58 ha h57
    have g58v : get s58 24 = addr (i+1) := by
      rw [v58,((w57 24).trans (((w56 24 (by decide) (by decide)).trans (((w55 24 (by decide) (by decide)).trans (k24_s45)))))),incAddr]
    have b58 : s58.mem = s57.mem := m58
    obtain ⟨s59,h59,l59,w59,m59⟩ := op59 ha h58
    have b59 : s59.mem = s57.mem := ((m59).trans (b58))
    have nextRank : get s59 25 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w59 25).trans (((w58 25 (by decide) (by decide)).trans (((w57 25).trans (g56v))))))
    have wrote : Stored (bytes s) (bytes s59) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b59];exact write
    refine ⟨s59,⟨h59,
      ((w59 19).trans (((w58 19 (by decide) (by decide)).trans (((w57 19).trans (((w56 19 (by decide) (by decide)).trans (((w55 19 (by decide) (by decide)).trans (k19_s45)))))))))),
      ((w59 21).trans (((w58 21 (by decide) (by decide)).trans (((w57 21).trans (((w56 21 (by decide) (by decide)).trans (((w55 21 (by decide) (by decide)).trans (k21_s45)))))))))),
      ((w59 20).trans (((w58 20 (by decide) (by decide)).trans (((w57 20).trans (((w56 20 (by decide) (by decide)).trans (((w55 20 (by decide) (by decide)).trans (k20_s45)))))))))),
      ((w59 23).trans (((w58 23 (by decide) (by decide)).trans (((w57 23).trans (((w56 23 (by decide) (by decide)).trans (((w55 23 (by decide) (by decide)).trans (k23_s45)))))))))),
      ((w59 26).trans (((w58 26 (by decide) (by decide)).trans (((w57 26).trans (((w56 26 (by decide) (by decide)).trans (((w55 26 (by decide) (by decide)).trans (k26_s45)))))))))),
      ((w59 22).trans (((w58 22 (by decide) (by decide)).trans (((w57 22).trans (((w56 22 (by decide) (by decide)).trans (((w55 22 (by decide) (by decide)).trans (k22_s45)))))))))),
      ((w59 24).trans (g58v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_left eqf];exact (l40.join (l42.join (l43.join (l45.join (l55.join (l56.join (l57.join (l58.join l59))))))))
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_left eqf]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_left eqf,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right eqf] at h45
  have k19_s45 := ((w45 19).trans (((w43 19).trans (((w42 19 (by decide) (by decide)).trans (((w40 19).trans (g19))))))))
  have k21_s45 := ((w45 21).trans (((w43 21).trans (((w42 21 (by decide) (by decide)).trans (((w40 21).trans (g21))))))))
  have k20_s45 := ((w45 20).trans (((w43 20).trans (((w42 20 (by decide) (by decide)).trans (((w40 20).trans (g20))))))))
  have k23_s45 := ((w45 23).trans (((w43 23).trans (((w42 23 (by decide) (by decide)).trans (((w40 23).trans (g23))))))))
  have k26_s45 := ((w45 26).trans (((w43 26).trans (((w42 26 (by decide) (by decide)).trans (((w40 26).trans (g26))))))))
  have k22_s45 := ((w45 22).trans (((w43 22).trans (((w42 22 (by decide) (by decide)).trans (((w40 22).trans (g22))))))))
  have k24_s45 := ((w45 24).trans (((w43 24).trans (((w42 24 (by decide) (by decide)).trans (((w40 24).trans (g24))))))))
  have k25_s45 := ((w45 25).trans (((w43 25).trans (((w42 25 (by decide) (by decide)).trans (((w40 25).trans (g25))))))))
  obtain ⟨s46,h46,l46,v46,w46,m46⟩ := op46 ha h45
  have g46v : get s46 10 = addr (row a (i)) := by
    rw [v46,k23_s45,k24_s45,k26_s45,multAddr,addAddr,row]
  have b46 : s46.mem = s.mem := ((m46).trans (b45))
  have rp : Read a (row a i+80) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have val : u64At (bytes s) (row a i+80) = parent m a i :=
    wordEq rp.fit (fun q hq => inv.store _ ((rowWord he hi (p:=80) (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)).2.2 _ hq))
  unfold bytes at val
  obtain ⟨s47,h47,l47,v47,w47,m47⟩ := op47 ha h46 rp (by rw [g46v];exact addAddr _ 80)
  have g47v : get s47 11 = addr (parent m a i) := by
    rw [v47,b46,val]
  have b47 : s47.mem = s.mem := ((m47).trans (b46))
  have plt : parent m a i < 2^64 := GetCurrentStoreEpoch.u64At_lt _ _
  obtain ⟨s48,h48,l48,w48,m48⟩ := op48 ha h47 (parent m a i = missing) (by
    rw [g47v];exact addrEq plt (by decide))
  have b48 : s48.mem = s.mem := ((m48).trans (b47))
  by_cases miss : parent m a i = missing
  · rw [ite_eq_left miss] at h48
    have live : keep m a f i = false := by
      rw [keep_step he hi,ite_eq_right eqf,ite_eq_left miss]
    have k19_s48 := ((w48 19).trans (((w47 19 (by decide) (by decide)).trans (((w46 19 (by decide) (by decide)).trans (k19_s45))))))
    have k21_s48 := ((w48 21).trans (((w47 21 (by decide) (by decide)).trans (((w46 21 (by decide) (by decide)).trans (k21_s45))))))
    have k20_s48 := ((w48 20).trans (((w47 20 (by decide) (by decide)).trans (((w46 20 (by decide) (by decide)).trans (k20_s45))))))
    have k23_s48 := ((w48 23).trans (((w47 23 (by decide) (by decide)).trans (((w46 23 (by decide) (by decide)).trans (k23_s45))))))
    have k26_s48 := ((w48 26).trans (((w47 26 (by decide) (by decide)).trans (((w46 26 (by decide) (by decide)).trans (k26_s45))))))
    have k22_s48 := ((w48 22).trans (((w47 22 (by decide) (by decide)).trans (((w46 22 (by decide) (by decide)).trans (k22_s45))))))
    have k24_s48 := ((w48 24).trans (((w47 24 (by decide) (by decide)).trans (((w46 24 (by decide) (by decide)).trans (k24_s45))))))
    have k25_s48 := ((w48 25).trans (((w47 25 (by decide) (by decide)).trans (((w46 25 (by decide) (by decide)).trans (k25_s45))))))
    have k9_s48 := ((w48 9).trans (((w47 9 (by decide) (by decide)).trans (((w46 9 (by decide) (by decide)).trans (((w45 9).trans (((w43 9).trans (v42))))))))))
    obtain ⟨s57,h57,l57,w57,write⟩ := op57 ha h48 ri (by rw [k20_s48,k24_s48];exact cellShift _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact k9_s48)
    unfold bytes at write;rw [b48] at write
    obtain ⟨s58,h58,l58,v58,w58,m58⟩ := op58 ha h57
    have g58v : get s58 24 = addr (i+1) := by
      rw [v58,((w57 24).trans (k24_s48)),incAddr]
    have b58 : s58.mem = s57.mem := m58
    obtain ⟨s59,h59,l59,w59,m59⟩ := op59 ha h58
    have b59 : s59.mem = s57.mem := ((m59).trans (b58))
    have nextRank : get s59 25 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w59 25).trans (((w58 25 (by decide) (by decide)).trans (((w57 25).trans (k25_s48))))))
    have wrote : Stored (bytes s) (bytes s59) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b59];exact write
    refine ⟨s59,⟨h59,
      ((w59 19).trans (((w58 19 (by decide) (by decide)).trans (((w57 19).trans (k19_s48)))))),
      ((w59 21).trans (((w58 21 (by decide) (by decide)).trans (((w57 21).trans (k21_s48)))))),
      ((w59 20).trans (((w58 20 (by decide) (by decide)).trans (((w57 20).trans (k20_s48)))))),
      ((w59 23).trans (((w58 23 (by decide) (by decide)).trans (((w57 23).trans (k23_s48)))))),
      ((w59 26).trans (((w58 26 (by decide) (by decide)).trans (((w57 26).trans (k26_s48)))))),
      ((w59 22).trans (((w58 22 (by decide) (by decide)).trans (((w57 22).trans (k22_s48)))))),
      ((w59 24).trans (g58v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_left miss];exact (l40.join (l42.join (l43.join (l45.join (l46.join (l47.join (l48.join (l57.join (l58.join l59)))))))))
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_left miss]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed rp
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_left miss,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right miss] at h48
  have pi := (he.order i hi).resolve_left miss
  have pn := Nat.lt_trans pi hi
  have recur : keep m a f i = keep m a f (parent m a i) := by rw [keep_step he hi,ite_eq_right eqf,ite_eq_right miss]
  obtain ⟨s50,h50,l50,w50,m50⟩ := op50 ha h48 (parent m a i < f) (by
    rw [((w48 11).trans (g47v)),((w48 22).trans (((w47 22 (by decide) (by decide)).trans (((w46 22 (by decide) (by decide)).trans (k22_s45)))))),asNat plt,asNat ft])
  have b50 : s50.mem = s.mem := ((m50).trans (b48))
  by_cases low : parent m a i < f
  · rw [ite_eq_left low] at h50
    have live : keep m a f i = false := by
      rw [recur,earlier he pn low]
    have k19_s50 := ((w50 19).trans (((w48 19).trans (((w47 19 (by decide) (by decide)).trans (((w46 19 (by decide) (by decide)).trans (k19_s45))))))))
    have k21_s50 := ((w50 21).trans (((w48 21).trans (((w47 21 (by decide) (by decide)).trans (((w46 21 (by decide) (by decide)).trans (k21_s45))))))))
    have k20_s50 := ((w50 20).trans (((w48 20).trans (((w47 20 (by decide) (by decide)).trans (((w46 20 (by decide) (by decide)).trans (k20_s45))))))))
    have k23_s50 := ((w50 23).trans (((w48 23).trans (((w47 23 (by decide) (by decide)).trans (((w46 23 (by decide) (by decide)).trans (k23_s45))))))))
    have k26_s50 := ((w50 26).trans (((w48 26).trans (((w47 26 (by decide) (by decide)).trans (((w46 26 (by decide) (by decide)).trans (k26_s45))))))))
    have k22_s50 := ((w50 22).trans (((w48 22).trans (((w47 22 (by decide) (by decide)).trans (((w46 22 (by decide) (by decide)).trans (k22_s45))))))))
    have k24_s50 := ((w50 24).trans (((w48 24).trans (((w47 24 (by decide) (by decide)).trans (((w46 24 (by decide) (by decide)).trans (k24_s45))))))))
    have k25_s50 := ((w50 25).trans (((w48 25).trans (((w47 25 (by decide) (by decide)).trans (((w46 25 (by decide) (by decide)).trans (k25_s45))))))))
    have k9_s50 := ((w50 9).trans (((w48 9).trans (((w47 9 (by decide) (by decide)).trans (((w46 9 (by decide) (by decide)).trans (((w45 9).trans (((w43 9).trans (v42))))))))))))
    obtain ⟨s57,h57,l57,w57,write⟩ := op57 ha h50 ri (by rw [k20_s50,k24_s50];exact cellShift _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact k9_s50)
    unfold bytes at write;rw [b50] at write
    obtain ⟨s58,h58,l58,v58,w58,m58⟩ := op58 ha h57
    have g58v : get s58 24 = addr (i+1) := by
      rw [v58,((w57 24).trans (k24_s50)),incAddr]
    have b58 : s58.mem = s57.mem := m58
    obtain ⟨s59,h59,l59,w59,m59⟩ := op59 ha h58
    have b59 : s59.mem = s57.mem := ((m59).trans (b58))
    have nextRank : get s59 25 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w59 25).trans (((w58 25 (by decide) (by decide)).trans (((w57 25).trans (k25_s50))))))
    have wrote : Stored (bytes s) (bytes s59) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b59];exact write
    refine ⟨s59,⟨h59,
      ((w59 19).trans (((w58 19 (by decide) (by decide)).trans (((w57 19).trans (k19_s50)))))),
      ((w59 21).trans (((w58 21 (by decide) (by decide)).trans (((w57 21).trans (k21_s50)))))),
      ((w59 20).trans (((w58 20 (by decide) (by decide)).trans (((w57 20).trans (k20_s50)))))),
      ((w59 23).trans (((w58 23 (by decide) (by decide)).trans (((w57 23).trans (k23_s50)))))),
      ((w59 26).trans (((w58 26 (by decide) (by decide)).trans (((w57 26).trans (k26_s50)))))),
      ((w59 22).trans (((w58 22 (by decide) (by decide)).trans (((w57 22).trans (k22_s50)))))),
      ((w59 24).trans (g58v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_left low];exact (l40.join (l42.join (l43.join (l45.join (l46.join (l47.join (l48.join (l50.join (l57.join (l58.join l59))))))))))
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_left low]
      apply localSafe
      all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed rp
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_left low,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right low] at h50
  have k19_s50 := ((w50 19).trans (((w48 19).trans (((w47 19 (by decide) (by decide)).trans (((w46 19 (by decide) (by decide)).trans (k19_s45))))))))
  have k21_s50 := ((w50 21).trans (((w48 21).trans (((w47 21 (by decide) (by decide)).trans (((w46 21 (by decide) (by decide)).trans (k21_s45))))))))
  have k20_s50 := ((w50 20).trans (((w48 20).trans (((w47 20 (by decide) (by decide)).trans (((w46 20 (by decide) (by decide)).trans (k20_s45))))))))
  have k23_s50 := ((w50 23).trans (((w48 23).trans (((w47 23 (by decide) (by decide)).trans (((w46 23 (by decide) (by decide)).trans (k23_s45))))))))
  have k26_s50 := ((w50 26).trans (((w48 26).trans (((w47 26 (by decide) (by decide)).trans (((w46 26 (by decide) (by decide)).trans (k26_s45))))))))
  have k22_s50 := ((w50 22).trans (((w48 22).trans (((w47 22 (by decide) (by decide)).trans (((w46 22 (by decide) (by decide)).trans (k22_s45))))))))
  have k24_s50 := ((w50 24).trans (((w48 24).trans (((w47 24 (by decide) (by decide)).trans (((w46 24 (by decide) (by decide)).trans (k24_s45))))))))
  have k25_s50 := ((w50 25).trans (((w48 25).trans (((w47 25 (by decide) (by decide)).trans (((w46 25 (by decide) (by decide)).trans (k25_s45))))))))
  have k9_s50 := ((w50 9).trans (((w48 9).trans (((w47 9 (by decide) (by decide)).trans (((w46 9 (by decide) (by decide)).trans (((w45 9).trans (((w43 9).trans (v42))))))))))))
  have pr := (cellWrite he ok pn).toRead
  have mapped := inv.entries _ pi
  unfold bytes at mapped
  obtain ⟨s52,h52,l52,v52,w52,m52⟩ := op52 ha h50 pr (by rw [k20_s50,((w50 11).trans (((w48 11).trans (g47v))))];exact cellShift _ _)
  have g52v : get s52 12 = addr (remap m a f (parent m a i)) := by
    rw [v52,b50,mapped]
  have b52 : s52.mem = s.mem := ((m52).trans (b50))
  obtain ⟨s53,h53,l53,w53,m53⟩ := op53 ha h52 (remap m a f (parent m a i) = missing) (by
    rw [g52v];exact addrEq (remapFit he pn) (by decide))
  have b53 : s53.mem = s.mem := ((m53).trans (b52))
  by_cases gone : remap m a f (parent m a i) = missing
  · rw [ite_eq_left gone] at h53
    have live : keep m a f i = false := by
      rw [recur];exact Bool.eq_false_iff.mpr (fun hl => (remap_live he pn).mpr hl gone)
    have k19_s53 := ((w53 19).trans (((w52 19 (by decide) (by decide)).trans (k19_s50))))
    have k21_s53 := ((w53 21).trans (((w52 21 (by decide) (by decide)).trans (k21_s50))))
    have k20_s53 := ((w53 20).trans (((w52 20 (by decide) (by decide)).trans (k20_s50))))
    have k23_s53 := ((w53 23).trans (((w52 23 (by decide) (by decide)).trans (k23_s50))))
    have k26_s53 := ((w53 26).trans (((w52 26 (by decide) (by decide)).trans (k26_s50))))
    have k22_s53 := ((w53 22).trans (((w52 22 (by decide) (by decide)).trans (k22_s50))))
    have k24_s53 := ((w53 24).trans (((w52 24 (by decide) (by decide)).trans (k24_s50))))
    have k25_s53 := ((w53 25).trans (((w52 25 (by decide) (by decide)).trans (k25_s50))))
    have k9_s53 := ((w53 9).trans (((w52 9 (by decide) (by decide)).trans (k9_s50))))
    obtain ⟨s57,h57,l57,w57,write⟩ := op57 ha h53 ri (by rw [k20_s53,k24_s53];exact cellShift _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact k9_s53)
    unfold bytes at write;rw [b53] at write
    obtain ⟨s58,h58,l58,v58,w58,m58⟩ := op58 ha h57
    have g58v : get s58 24 = addr (i+1) := by
      rw [v58,((w57 24).trans (k24_s53)),incAddr]
    have b58 : s58.mem = s57.mem := m58
    obtain ⟨s59,h59,l59,w59,m59⟩ := op59 ha h58
    have b59 : s59.mem = s57.mem := ((m59).trans (b58))
    have nextRank : get s59 25 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w59 25).trans (((w58 25 (by decide) (by decide)).trans (((w57 25).trans (k25_s53))))))
    have wrote : Stored (bytes s) (bytes s59) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b59];exact write
    refine ⟨s59,⟨h59,
      ((w59 19).trans (((w58 19 (by decide) (by decide)).trans (((w57 19).trans (k19_s53)))))),
      ((w59 21).trans (((w58 21 (by decide) (by decide)).trans (((w57 21).trans (k21_s53)))))),
      ((w59 20).trans (((w58 20 (by decide) (by decide)).trans (((w57 20).trans (k20_s53)))))),
      ((w59 23).trans (((w58 23 (by decide) (by decide)).trans (((w57 23).trans (k23_s53)))))),
      ((w59 26).trans (((w58 26 (by decide) (by decide)).trans (((w57 26).trans (k26_s53)))))),
      ((w59 22).trans (((w58 22 (by decide) (by decide)).trans (((w57 22).trans (k22_s53)))))),
      ((w59 24).trans (g58v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low];exact (l40.join (l42.join (l43.join (l45.join (l46.join (l47.join (l48.join (l50.join (l52.join (l53.join (l57.join (l58.join l59))))))))))))
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low]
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
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right gone] at h53
  have live : keep m a f i = true := by
    rw [recur];exact (remap_live he pn).mp gone
  have k19_s53 := ((w53 19).trans (((w52 19 (by decide) (by decide)).trans (k19_s50))))
  have k21_s53 := ((w53 21).trans (((w52 21 (by decide) (by decide)).trans (k21_s50))))
  have k20_s53 := ((w53 20).trans (((w52 20 (by decide) (by decide)).trans (k20_s50))))
  have k23_s53 := ((w53 23).trans (((w52 23 (by decide) (by decide)).trans (k23_s50))))
  have k26_s53 := ((w53 26).trans (((w52 26 (by decide) (by decide)).trans (k26_s50))))
  have k22_s53 := ((w53 22).trans (((w52 22 (by decide) (by decide)).trans (k22_s50))))
  have k24_s53 := ((w53 24).trans (((w52 24 (by decide) (by decide)).trans (k24_s50))))
  have k25_s53 := ((w53 25).trans (((w52 25 (by decide) (by decide)).trans (k25_s50))))
  have k9_s53 := ((w53 9).trans (((w52 9 (by decide) (by decide)).trans (k9_s50))))
  obtain ⟨s55,h55,l55,v55,w55,m55⟩ := op55 ha h53
  have g55v : get s55 9 = addr (rank m a f i) := by
    rw [v55,k25_s53]
  have b55 : s55.mem = s.mem := ((m55).trans (b53))
  obtain ⟨s56,h56,l56,v56,w56,m56⟩ := op56 ha h55
  have g56v : get s56 25 = addr (rank m a f i+1) := by
    rw [v56,((w55 25 (by decide) (by decide)).trans (k25_s53)),incAddr]
  have b56 : s56.mem = s.mem := ((m56).trans (b55))
  obtain ⟨s57,h57,l57,w57,write⟩ := op57 ha h56 ri (by rw [((w56 20 (by decide) (by decide)).trans (((w55 20 (by decide) (by decide)).trans (k20_s53)))),((w56 24 (by decide) (by decide)).trans (((w55 24 (by decide) (by decide)).trans (k24_s53))))];exact cellShift _ _) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact ((w56 9 (by decide) (by decide)).trans (g55v)))
  unfold bytes at write;rw [b56] at write
  obtain ⟨s58,h58,l58,v58,w58,m58⟩ := op58 ha h57
  have g58v : get s58 24 = addr (i+1) := by
    rw [v58,((w57 24).trans (((w56 24 (by decide) (by decide)).trans (((w55 24 (by decide) (by decide)).trans (k24_s53)))))),incAddr]
  have b58 : s58.mem = s57.mem := m58
  obtain ⟨s59,h59,l59,w59,m59⟩ := op59 ha h58
  have b59 : s59.mem = s57.mem := ((m59).trans (b58))
  have nextRank : get s59 25 = addr (rank m a f (i+1)) := by
    rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w59 25).trans (((w58 25 (by decide) (by decide)).trans (((w57 25).trans (g56v))))))
  have wrote : Stored (bytes s) (bytes s59) (cell a i) 8 (remap m a f i) := by
    unfold bytes;rw [b59];exact write
  refine ⟨s59,⟨h59,
    ((w59 19).trans (((w58 19 (by decide) (by decide)).trans (((w57 19).trans (((w56 19 (by decide) (by decide)).trans (((w55 19 (by decide) (by decide)).trans (k19_s53)))))))))),
    ((w59 21).trans (((w58 21 (by decide) (by decide)).trans (((w57 21).trans (((w56 21 (by decide) (by decide)).trans (((w55 21 (by decide) (by decide)).trans (k21_s53)))))))))),
    ((w59 20).trans (((w58 20 (by decide) (by decide)).trans (((w57 20).trans (((w56 20 (by decide) (by decide)).trans (((w55 20 (by decide) (by decide)).trans (k20_s53)))))))))),
    ((w59 23).trans (((w58 23 (by decide) (by decide)).trans (((w57 23).trans (((w56 23 (by decide) (by decide)).trans (((w55 23 (by decide) (by decide)).trans (k23_s53)))))))))),
    ((w59 26).trans (((w58 26 (by decide) (by decide)).trans (((w57 26).trans (((w56 26 (by decide) (by decide)).trans (((w55 26 (by decide) (by decide)).trans (k26_s53)))))))))),
    ((w59 22).trans (((w58 22 (by decide) (by decide)).trans (((w57 22).trans (((w56 22 (by decide) (by decide)).trans (((w55 22 (by decide) (by decide)).trans (k22_s53)))))))))),
    ((w59 24).trans (g58v)),
    nextRank⟩,?_,wrote⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low];exact (l40.join (l42.join (l43.join (l45.join (l46.join (l47.join (l48.join (l50.join (l52.join (l53.join (l55.join (l56.join (l57.join (l58.join l59))))))))))))))
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low]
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
      | with_reducible exact writeAllowed ri
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low,List.length_cons,List.length_nil];decide
  · exact keepBytes ri wrote

end Lantern.Proofs.ARM64.StorePrune
