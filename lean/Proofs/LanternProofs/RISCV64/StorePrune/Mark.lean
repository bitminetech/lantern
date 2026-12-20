import LanternProofs.RISCV64.StorePrune.Skip

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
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
  obtain ⟨h,g9,g19,g18,g21,g31,g20,g22,g23⟩ := start
  obtain ⟨s142,h142,l142,w142,m142⟩ := op142 ha h (False) (by
    rw [g19,g22,asNat (blocksFit he),asNat (Nat.lt_trans hi (blocksFit he))];exact iff_false_intro (Nat.not_le.mpr hi))
  have b142 : s142.cpu.mem = s.cpu.mem := m142
  rw [ite_false] at h142
  obtain ⟨s146,h146,l146,w146⟩ := op146 ha h142
  have b146 : s146.cpu.mem = s.cpu.mem := ((w146.mem).trans (b142))
  obtain ⟨s148,h148,l148,w148,m148⟩ := op148 ha h146 (i < f) (by
    rw [((w146.other 22 (by decide)).trans (((w142 22).trans (g22)))),((w146.other 20 (by decide)).trans (((w142 20).trans (g20)))),asNat lt,asNat ft])
  have b148 : s148.cpu.mem = s.cpu.mem := ((m148).trans (b146))
  by_cases early : i < f
  · rw [ite_eq_left early] at h148
    have live : keep m a f i = false := by
      exact earlier he hi early
    have k9_s148 := ((w148 9).trans (((w146.other 9 (by decide)).trans (((w142 9).trans (g9))))))
    have k19_s148 := ((w148 19).trans (((w146.other 19 (by decide)).trans (((w142 19).trans (g19))))))
    have k18_s148 := ((w148 18).trans (((w146.other 18 (by decide)).trans (((w142 18).trans (g18))))))
    have k21_s148 := ((w148 21).trans (((w146.other 21 (by decide)).trans (((w142 21).trans (g21))))))
    have k31_s148 := ((w148 31).trans (((w146.other 31 (by decide)).trans (((w142 31).trans (g31))))))
    have k20_s148 := ((w148 20).trans (((w146.other 20 (by decide)).trans (((w142 20).trans (g20))))))
    have k22_s148 := ((w148 22).trans (((w146.other 22 (by decide)).trans (((w142 22).trans (g22))))))
    have k23_s148 := ((w148 23).trans (((w146.other 23 (by decide)).trans (((w142 23).trans (g23))))))
    obtain ⟨s196,h196,l196,w196⟩ := op196 ha h148
    have g196v : s196.cpu.reg 6 = addr (8 * i) := by
      rw [w196.value,k22_s148,prod8]
    have b196 : s196.cpu.mem = s.cpu.mem := ((w196.mem).trans (b148))
    obtain ⟨s200,h200,l200,w200⟩ := op200 ha h196
    have g200v : s200.cpu.reg 6 = addr (cell a i) := by
      rw [w200.value,g196v,((w196.other 18 (by decide)).trans (k18_s148)),cellAdd]
    have b200 : s200.cpu.mem = s.cpu.mem := ((w200.mem).trans (b196))
    obtain ⟨s202,h202,l202,w202,write⟩ := op202 ha h200 ri (by rw [g200v];exact addAddr _ 0) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact ((w200.other 5 (by decide)).trans (((w196.other 5 (by decide)).trans (((w148 5).trans (w146.value)))))))
    unfold bytes at write;rw [b200] at write
    obtain ⟨s206,h206,l206,w206⟩ := op206 ha h202
    have g206v : s206.cpu.reg 22 = addr (i+1) := by
      rw [w206.value,((w202 22).trans (((w200.other 22 (by decide)).trans (((w196.other 22 (by decide)).trans (k22_s148)))))),incAddr]
    have b206 : s206.cpu.mem = s202.cpu.mem := w206.mem
    obtain ⟨s208,h208,l208,w208,m208⟩ := op208 ha h206
    have b208 : s208.cpu.mem = s202.cpu.mem := ((m208).trans (b206))
    have nextRank : s208.cpu.reg 23 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w208 23).trans (((w206.other 23 (by decide)).trans (((w202 23).trans (((w200.other 23 (by decide)).trans (((w196.other 23 (by decide)).trans (k23_s148))))))))))
    have wrote : Stored (bytes s) (bytes s208) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b208];exact write
    refine ⟨s208,⟨h208,
      ((w208 9).trans (((w206.other 9 (by decide)).trans (((w202 9).trans (((w200.other 9 (by decide)).trans (((w196.other 9 (by decide)).trans (k9_s148)))))))))),
      ((w208 19).trans (((w206.other 19 (by decide)).trans (((w202 19).trans (((w200.other 19 (by decide)).trans (((w196.other 19 (by decide)).trans (k19_s148)))))))))),
      ((w208 18).trans (((w206.other 18 (by decide)).trans (((w202 18).trans (((w200.other 18 (by decide)).trans (((w196.other 18 (by decide)).trans (k18_s148)))))))))),
      ((w208 21).trans (((w206.other 21 (by decide)).trans (((w202 21).trans (((w200.other 21 (by decide)).trans (((w196.other 21 (by decide)).trans (k21_s148)))))))))),
      ((w208 31).trans (((w206.other 31 (by decide)).trans (((w202 31).trans (((w200.other 31 (by decide)).trans (((w196.other 31 (by decide)).trans (k31_s148)))))))))),
      ((w208 20).trans (((w206.other 20 (by decide)).trans (((w202 20).trans (((w200.other 20 (by decide)).trans (((w196.other 20 (by decide)).trans (k20_s148)))))))))),
      ((w208 22).trans (g206v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_left early];exact (l142.join (l146.join (l148.join (l196.join (l200.join (l202.join (l206.join l208)))))))
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_left early]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_left early,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right early] at h148
  obtain ⟨s152,h152,l152,w152,m152⟩ := op152 ha h148 (i = f) (by
    rw [((w148 22).trans (((w146.other 22 (by decide)).trans (((w142 22).trans (g22)))))),((w148 20).trans (((w146.other 20 (by decide)).trans (((w142 20).trans (g20))))))];exact addrEq lt ft)
  have b152 : s152.cpu.mem = s.cpu.mem := ((m152).trans (b148))
  by_cases eqf : i = f
  · rw [ite_eq_left eqf] at h152
    have live : keep m a f i = true := by
      rw [keep_step he hi,ite_eq_left eqf]
    have k9_s152 := ((w152 9).trans (((w148 9).trans (((w146.other 9 (by decide)).trans (((w142 9).trans (g9))))))))
    have k19_s152 := ((w152 19).trans (((w148 19).trans (((w146.other 19 (by decide)).trans (((w142 19).trans (g19))))))))
    have k18_s152 := ((w152 18).trans (((w148 18).trans (((w146.other 18 (by decide)).trans (((w142 18).trans (g18))))))))
    have k21_s152 := ((w152 21).trans (((w148 21).trans (((w146.other 21 (by decide)).trans (((w142 21).trans (g21))))))))
    have k31_s152 := ((w152 31).trans (((w148 31).trans (((w146.other 31 (by decide)).trans (((w142 31).trans (g31))))))))
    have k20_s152 := ((w152 20).trans (((w148 20).trans (((w146.other 20 (by decide)).trans (((w142 20).trans (g20))))))))
    have k22_s152 := ((w152 22).trans (((w148 22).trans (((w146.other 22 (by decide)).trans (((w142 22).trans (g22))))))))
    have k23_s152 := ((w152 23).trans (((w148 23).trans (((w146.other 23 (by decide)).trans (((w142 23).trans (g23))))))))
    have k5_s152 := ((w152 5).trans (((w148 5).trans (w146.value))))
    obtain ⟨s192,h192,l192,w192⟩ := op192 ha h152
    have g192v : s192.cpu.reg 5 = addr (rank m a f i) := by
      rw [w192.value,k23_s152]
    have b192 : s192.cpu.mem = s.cpu.mem := ((w192.mem).trans (b152))
    obtain ⟨s194,h194,l194,w194⟩ := op194 ha h192
    have g194v : s194.cpu.reg 23 = addr (rank m a f i+1) := by
      rw [w194.value,((w192.other 23 (by decide)).trans (k23_s152)),incAddr]
    have b194 : s194.cpu.mem = s.cpu.mem := ((w194.mem).trans (b192))
    obtain ⟨s196,h196,l196,w196⟩ := op196 ha h194
    have g196v : s196.cpu.reg 6 = addr (8 * i) := by
      rw [w196.value,((w194.other 22 (by decide)).trans (((w192.other 22 (by decide)).trans (k22_s152)))),prod8]
    have b196 : s196.cpu.mem = s.cpu.mem := ((w196.mem).trans (b194))
    obtain ⟨s200,h200,l200,w200⟩ := op200 ha h196
    have g200v : s200.cpu.reg 6 = addr (cell a i) := by
      rw [w200.value,g196v,((w196.other 18 (by decide)).trans (((w194.other 18 (by decide)).trans (((w192.other 18 (by decide)).trans (k18_s152)))))),cellAdd]
    have b200 : s200.cpu.mem = s.cpu.mem := ((w200.mem).trans (b196))
    obtain ⟨s202,h202,l202,w202,write⟩ := op202 ha h200 ri (by rw [g200v];exact addAddr _ 0) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact ((w200.other 5 (by decide)).trans (((w196.other 5 (by decide)).trans (((w194.other 5 (by decide)).trans (g192v)))))))
    unfold bytes at write;rw [b200] at write
    obtain ⟨s206,h206,l206,w206⟩ := op206 ha h202
    have g206v : s206.cpu.reg 22 = addr (i+1) := by
      rw [w206.value,((w202 22).trans (((w200.other 22 (by decide)).trans (((w196.other 22 (by decide)).trans (((w194.other 22 (by decide)).trans (((w192.other 22 (by decide)).trans (k22_s152)))))))))),incAddr]
    have b206 : s206.cpu.mem = s202.cpu.mem := w206.mem
    obtain ⟨s208,h208,l208,w208,m208⟩ := op208 ha h206
    have b208 : s208.cpu.mem = s202.cpu.mem := ((m208).trans (b206))
    have nextRank : s208.cpu.reg 23 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w208 23).trans (((w206.other 23 (by decide)).trans (((w202 23).trans (((w200.other 23 (by decide)).trans (((w196.other 23 (by decide)).trans (g194v))))))))))
    have wrote : Stored (bytes s) (bytes s208) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b208];exact write
    refine ⟨s208,⟨h208,
      ((w208 9).trans (((w206.other 9 (by decide)).trans (((w202 9).trans (((w200.other 9 (by decide)).trans (((w196.other 9 (by decide)).trans (((w194.other 9 (by decide)).trans (((w192.other 9 (by decide)).trans (k9_s152)))))))))))))),
      ((w208 19).trans (((w206.other 19 (by decide)).trans (((w202 19).trans (((w200.other 19 (by decide)).trans (((w196.other 19 (by decide)).trans (((w194.other 19 (by decide)).trans (((w192.other 19 (by decide)).trans (k19_s152)))))))))))))),
      ((w208 18).trans (((w206.other 18 (by decide)).trans (((w202 18).trans (((w200.other 18 (by decide)).trans (((w196.other 18 (by decide)).trans (((w194.other 18 (by decide)).trans (((w192.other 18 (by decide)).trans (k18_s152)))))))))))))),
      ((w208 21).trans (((w206.other 21 (by decide)).trans (((w202 21).trans (((w200.other 21 (by decide)).trans (((w196.other 21 (by decide)).trans (((w194.other 21 (by decide)).trans (((w192.other 21 (by decide)).trans (k21_s152)))))))))))))),
      ((w208 31).trans (((w206.other 31 (by decide)).trans (((w202 31).trans (((w200.other 31 (by decide)).trans (((w196.other 31 (by decide)).trans (((w194.other 31 (by decide)).trans (((w192.other 31 (by decide)).trans (k31_s152)))))))))))))),
      ((w208 20).trans (((w206.other 20 (by decide)).trans (((w202 20).trans (((w200.other 20 (by decide)).trans (((w196.other 20 (by decide)).trans (((w194.other 20 (by decide)).trans (((w192.other 20 (by decide)).trans (k20_s152)))))))))))))),
      ((w208 22).trans (g206v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_left eqf];exact (l142.join (l146.join (l148.join (l152.join (l192.join (l194.join (l196.join (l200.join (l202.join (l206.join l208))))))))))
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_left eqf]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact writeAllowed ri
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_left eqf,List.length_cons,List.length_nil];decide
    · exact keepBytes ri wrote
  rw [ite_eq_right eqf] at h152
  have k9_s152 := ((w152 9).trans (((w148 9).trans (((w146.other 9 (by decide)).trans (((w142 9).trans (g9))))))))
  have k19_s152 := ((w152 19).trans (((w148 19).trans (((w146.other 19 (by decide)).trans (((w142 19).trans (g19))))))))
  have k18_s152 := ((w152 18).trans (((w148 18).trans (((w146.other 18 (by decide)).trans (((w142 18).trans (g18))))))))
  have k21_s152 := ((w152 21).trans (((w148 21).trans (((w146.other 21 (by decide)).trans (((w142 21).trans (g21))))))))
  have k31_s152 := ((w152 31).trans (((w148 31).trans (((w146.other 31 (by decide)).trans (((w142 31).trans (g31))))))))
  have k20_s152 := ((w152 20).trans (((w148 20).trans (((w146.other 20 (by decide)).trans (((w142 20).trans (g20))))))))
  have k22_s152 := ((w152 22).trans (((w148 22).trans (((w146.other 22 (by decide)).trans (((w142 22).trans (g22))))))))
  have k23_s152 := ((w152 23).trans (((w148 23).trans (((w146.other 23 (by decide)).trans (((w142 23).trans (g23))))))))
  have k5_s152 := ((w152 5).trans (((w148 5).trans (w146.value))))
  obtain ⟨s156,h156,l156,w156⟩ := op156 ha h152 k31_s152
  have g156v : s156.cpu.reg 6 = addr ((i) * stride a.preset) := by
    rw [w156.value,k22_s152,k31_s152,multAddr]
  have b156 : s156.cpu.mem = s.cpu.mem := ((w156.mem).trans (b152))
  obtain ⟨s160,h160,l160,w160⟩ := op160 ha h156
  have g160v : s160.cpu.reg 6 = addr (row a (i)) := by
    rw [w160.value,g156v,((w156.other 21 (by decide)).trans (k21_s152)),BitVec.add_comm,addAddr,row]
  have b160 : s160.cpu.mem = s.cpu.mem := ((w160.mem).trans (b156))
  have rp : Read a (row a i+80) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have val : u64At (bytes s) (row a i+80) = parent m a i :=
    wordEq rp.fit (fun q hq => inv.store _ ((rowWord he hi (p:=80) (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)).2.2 _ hq))
  unfold bytes at val
  obtain ⟨s162,h162,l162,w162⟩ := op162 ha h160 rp (by rw [g160v];exact addAddr _ 80)
  have g162v : s162.cpu.reg 7 = addr (parent m a i) := by
    rw [w162.value,b160,val]
  have b162 : s162.cpu.mem = s.cpu.mem := ((w162.mem).trans (b160))
  obtain ⟨s166,h166,l166,w166⟩ := op166 ha h162
  have b166 : s166.cpu.mem = s.cpu.mem := ((w166.mem).trans (b162))
  have plt : parent m a i < 2^64 := GetCurrentStoreEpoch.u64At_lt _ _
  obtain ⟨s168,h168,l168,w168,m168⟩ := op168 ha h166 (parent m a i = missing) (by
    rw [((w166.other 7 (by decide)).trans (g162v)),w166.value];exact addrEq plt (by decide))
  have b168 : s168.cpu.mem = s.cpu.mem := ((m168).trans (b166))
  by_cases miss : parent m a i = missing
  · rw [ite_eq_left miss] at h168
    have live : keep m a f i = false := by
      rw [keep_step he hi,ite_eq_right eqf,ite_eq_left miss]
    have k9_s168 := ((w168 9).trans (((w166.other 9 (by decide)).trans (((w162.other 9 (by decide)).trans (((w160.other 9 (by decide)).trans (((w156.other 9 (by decide)).trans (k9_s152))))))))))
    have k19_s168 := ((w168 19).trans (((w166.other 19 (by decide)).trans (((w162.other 19 (by decide)).trans (((w160.other 19 (by decide)).trans (((w156.other 19 (by decide)).trans (k19_s152))))))))))
    have k18_s168 := ((w168 18).trans (((w166.other 18 (by decide)).trans (((w162.other 18 (by decide)).trans (((w160.other 18 (by decide)).trans (((w156.other 18 (by decide)).trans (k18_s152))))))))))
    have k21_s168 := ((w168 21).trans (((w166.other 21 (by decide)).trans (((w162.other 21 (by decide)).trans (((w160.other 21 (by decide)).trans (((w156.other 21 (by decide)).trans (k21_s152))))))))))
    have k31_s168 := ((w168 31).trans (((w166.other 31 (by decide)).trans (((w162.other 31 (by decide)).trans (((w160.other 31 (by decide)).trans (((w156.other 31 (by decide)).trans (k31_s152))))))))))
    have k20_s168 := ((w168 20).trans (((w166.other 20 (by decide)).trans (((w162.other 20 (by decide)).trans (((w160.other 20 (by decide)).trans (((w156.other 20 (by decide)).trans (k20_s152))))))))))
    have k22_s168 := ((w168 22).trans (((w166.other 22 (by decide)).trans (((w162.other 22 (by decide)).trans (((w160.other 22 (by decide)).trans (((w156.other 22 (by decide)).trans (k22_s152))))))))))
    have k23_s168 := ((w168 23).trans (((w166.other 23 (by decide)).trans (((w162.other 23 (by decide)).trans (((w160.other 23 (by decide)).trans (((w156.other 23 (by decide)).trans (k23_s152))))))))))
    have k5_s168 := ((w168 5).trans (((w166.other 5 (by decide)).trans (((w162.other 5 (by decide)).trans (((w160.other 5 (by decide)).trans (((w156.other 5 (by decide)).trans (k5_s152))))))))))
    obtain ⟨s196,h196,l196,w196⟩ := op196 ha h168
    have g196v : s196.cpu.reg 6 = addr (8 * i) := by
      rw [w196.value,k22_s168,prod8]
    have b196 : s196.cpu.mem = s.cpu.mem := ((w196.mem).trans (b168))
    obtain ⟨s200,h200,l200,w200⟩ := op200 ha h196
    have g200v : s200.cpu.reg 6 = addr (cell a i) := by
      rw [w200.value,g196v,((w196.other 18 (by decide)).trans (k18_s168)),cellAdd]
    have b200 : s200.cpu.mem = s.cpu.mem := ((w200.mem).trans (b196))
    obtain ⟨s202,h202,l202,w202,write⟩ := op202 ha h200 ri (by rw [g200v];exact addAddr _ 0) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact ((w200.other 5 (by decide)).trans (((w196.other 5 (by decide)).trans (k5_s168)))))
    unfold bytes at write;rw [b200] at write
    obtain ⟨s206,h206,l206,w206⟩ := op206 ha h202
    have g206v : s206.cpu.reg 22 = addr (i+1) := by
      rw [w206.value,((w202 22).trans (((w200.other 22 (by decide)).trans (((w196.other 22 (by decide)).trans (k22_s168)))))),incAddr]
    have b206 : s206.cpu.mem = s202.cpu.mem := w206.mem
    obtain ⟨s208,h208,l208,w208,m208⟩ := op208 ha h206
    have b208 : s208.cpu.mem = s202.cpu.mem := ((m208).trans (b206))
    have nextRank : s208.cpu.reg 23 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w208 23).trans (((w206.other 23 (by decide)).trans (((w202 23).trans (((w200.other 23 (by decide)).trans (((w196.other 23 (by decide)).trans (k23_s168))))))))))
    have wrote : Stored (bytes s) (bytes s208) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b208];exact write
    refine ⟨s208,⟨h208,
      ((w208 9).trans (((w206.other 9 (by decide)).trans (((w202 9).trans (((w200.other 9 (by decide)).trans (((w196.other 9 (by decide)).trans (k9_s168)))))))))),
      ((w208 19).trans (((w206.other 19 (by decide)).trans (((w202 19).trans (((w200.other 19 (by decide)).trans (((w196.other 19 (by decide)).trans (k19_s168)))))))))),
      ((w208 18).trans (((w206.other 18 (by decide)).trans (((w202 18).trans (((w200.other 18 (by decide)).trans (((w196.other 18 (by decide)).trans (k18_s168)))))))))),
      ((w208 21).trans (((w206.other 21 (by decide)).trans (((w202 21).trans (((w200.other 21 (by decide)).trans (((w196.other 21 (by decide)).trans (k21_s168)))))))))),
      ((w208 31).trans (((w206.other 31 (by decide)).trans (((w202 31).trans (((w200.other 31 (by decide)).trans (((w196.other 31 (by decide)).trans (k31_s168)))))))))),
      ((w208 20).trans (((w206.other 20 (by decide)).trans (((w202 20).trans (((w200.other 20 (by decide)).trans (((w196.other 20 (by decide)).trans (k20_s168)))))))))),
      ((w208 22).trans (g206v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_left miss];exact (l142.join (l146.join (l148.join (l152.join (l156.join (l160.join (l162.join (l166.join (l168.join (l196.join (l200.join (l202.join (l206.join l208)))))))))))))
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_left miss]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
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
  rw [ite_eq_right miss] at h168
  have pi := (he.order i hi).resolve_left miss
  have pn := Nat.lt_trans pi hi
  have recur : keep m a f i = keep m a f (parent m a i) := by rw [keep_step he hi,ite_eq_right eqf,ite_eq_right miss]
  obtain ⟨s172,h172,l172,w172,m172⟩ := op172 ha h168 (parent m a i < f) (by
    rw [((w168 7).trans (((w166.other 7 (by decide)).trans (g162v)))),((w168 20).trans (((w166.other 20 (by decide)).trans (((w162.other 20 (by decide)).trans (((w160.other 20 (by decide)).trans (((w156.other 20 (by decide)).trans (k20_s152)))))))))),asNat plt,asNat ft])
  have b172 : s172.cpu.mem = s.cpu.mem := ((m172).trans (b168))
  by_cases low : parent m a i < f
  · rw [ite_eq_left low] at h172
    have live : keep m a f i = false := by
      rw [recur,earlier he pn low]
    have k9_s172 := ((w172 9).trans (((w168 9).trans (((w166.other 9 (by decide)).trans (((w162.other 9 (by decide)).trans (((w160.other 9 (by decide)).trans (((w156.other 9 (by decide)).trans (k9_s152))))))))))))
    have k19_s172 := ((w172 19).trans (((w168 19).trans (((w166.other 19 (by decide)).trans (((w162.other 19 (by decide)).trans (((w160.other 19 (by decide)).trans (((w156.other 19 (by decide)).trans (k19_s152))))))))))))
    have k18_s172 := ((w172 18).trans (((w168 18).trans (((w166.other 18 (by decide)).trans (((w162.other 18 (by decide)).trans (((w160.other 18 (by decide)).trans (((w156.other 18 (by decide)).trans (k18_s152))))))))))))
    have k21_s172 := ((w172 21).trans (((w168 21).trans (((w166.other 21 (by decide)).trans (((w162.other 21 (by decide)).trans (((w160.other 21 (by decide)).trans (((w156.other 21 (by decide)).trans (k21_s152))))))))))))
    have k31_s172 := ((w172 31).trans (((w168 31).trans (((w166.other 31 (by decide)).trans (((w162.other 31 (by decide)).trans (((w160.other 31 (by decide)).trans (((w156.other 31 (by decide)).trans (k31_s152))))))))))))
    have k20_s172 := ((w172 20).trans (((w168 20).trans (((w166.other 20 (by decide)).trans (((w162.other 20 (by decide)).trans (((w160.other 20 (by decide)).trans (((w156.other 20 (by decide)).trans (k20_s152))))))))))))
    have k22_s172 := ((w172 22).trans (((w168 22).trans (((w166.other 22 (by decide)).trans (((w162.other 22 (by decide)).trans (((w160.other 22 (by decide)).trans (((w156.other 22 (by decide)).trans (k22_s152))))))))))))
    have k23_s172 := ((w172 23).trans (((w168 23).trans (((w166.other 23 (by decide)).trans (((w162.other 23 (by decide)).trans (((w160.other 23 (by decide)).trans (((w156.other 23 (by decide)).trans (k23_s152))))))))))))
    have k5_s172 := ((w172 5).trans (((w168 5).trans (((w166.other 5 (by decide)).trans (((w162.other 5 (by decide)).trans (((w160.other 5 (by decide)).trans (((w156.other 5 (by decide)).trans (k5_s152))))))))))))
    obtain ⟨s196,h196,l196,w196⟩ := op196 ha h172
    have g196v : s196.cpu.reg 6 = addr (8 * i) := by
      rw [w196.value,k22_s172,prod8]
    have b196 : s196.cpu.mem = s.cpu.mem := ((w196.mem).trans (b172))
    obtain ⟨s200,h200,l200,w200⟩ := op200 ha h196
    have g200v : s200.cpu.reg 6 = addr (cell a i) := by
      rw [w200.value,g196v,((w196.other 18 (by decide)).trans (k18_s172)),cellAdd]
    have b200 : s200.cpu.mem = s.cpu.mem := ((w200.mem).trans (b196))
    obtain ⟨s202,h202,l202,w202,write⟩ := op202 ha h200 ri (by rw [g200v];exact addAddr _ 0) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact ((w200.other 5 (by decide)).trans (((w196.other 5 (by decide)).trans (k5_s172)))))
    unfold bytes at write;rw [b200] at write
    obtain ⟨s206,h206,l206,w206⟩ := op206 ha h202
    have g206v : s206.cpu.reg 22 = addr (i+1) := by
      rw [w206.value,((w202 22).trans (((w200.other 22 (by decide)).trans (((w196.other 22 (by decide)).trans (k22_s172)))))),incAddr]
    have b206 : s206.cpu.mem = s202.cpu.mem := w206.mem
    obtain ⟨s208,h208,l208,w208,m208⟩ := op208 ha h206
    have b208 : s208.cpu.mem = s202.cpu.mem := ((m208).trans (b206))
    have nextRank : s208.cpu.reg 23 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w208 23).trans (((w206.other 23 (by decide)).trans (((w202 23).trans (((w200.other 23 (by decide)).trans (((w196.other 23 (by decide)).trans (k23_s172))))))))))
    have wrote : Stored (bytes s) (bytes s208) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b208];exact write
    refine ⟨s208,⟨h208,
      ((w208 9).trans (((w206.other 9 (by decide)).trans (((w202 9).trans (((w200.other 9 (by decide)).trans (((w196.other 9 (by decide)).trans (k9_s172)))))))))),
      ((w208 19).trans (((w206.other 19 (by decide)).trans (((w202 19).trans (((w200.other 19 (by decide)).trans (((w196.other 19 (by decide)).trans (k19_s172)))))))))),
      ((w208 18).trans (((w206.other 18 (by decide)).trans (((w202 18).trans (((w200.other 18 (by decide)).trans (((w196.other 18 (by decide)).trans (k18_s172)))))))))),
      ((w208 21).trans (((w206.other 21 (by decide)).trans (((w202 21).trans (((w200.other 21 (by decide)).trans (((w196.other 21 (by decide)).trans (k21_s172)))))))))),
      ((w208 31).trans (((w206.other 31 (by decide)).trans (((w202 31).trans (((w200.other 31 (by decide)).trans (((w196.other 31 (by decide)).trans (k31_s172)))))))))),
      ((w208 20).trans (((w206.other 20 (by decide)).trans (((w202 20).trans (((w200.other 20 (by decide)).trans (((w196.other 20 (by decide)).trans (k20_s172)))))))))),
      ((w208 22).trans (g206v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_left low];exact (l142.join (l146.join (l148.join (l152.join (l156.join (l160.join (l162.join (l166.join (l168.join (l172.join (l196.join (l200.join (l202.join (l206.join l208))))))))))))))
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_left low]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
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
  rw [ite_eq_right low] at h172
  have k9_s172 := ((w172 9).trans (((w168 9).trans (((w166.other 9 (by decide)).trans (((w162.other 9 (by decide)).trans (((w160.other 9 (by decide)).trans (((w156.other 9 (by decide)).trans (k9_s152))))))))))))
  have k19_s172 := ((w172 19).trans (((w168 19).trans (((w166.other 19 (by decide)).trans (((w162.other 19 (by decide)).trans (((w160.other 19 (by decide)).trans (((w156.other 19 (by decide)).trans (k19_s152))))))))))))
  have k18_s172 := ((w172 18).trans (((w168 18).trans (((w166.other 18 (by decide)).trans (((w162.other 18 (by decide)).trans (((w160.other 18 (by decide)).trans (((w156.other 18 (by decide)).trans (k18_s152))))))))))))
  have k21_s172 := ((w172 21).trans (((w168 21).trans (((w166.other 21 (by decide)).trans (((w162.other 21 (by decide)).trans (((w160.other 21 (by decide)).trans (((w156.other 21 (by decide)).trans (k21_s152))))))))))))
  have k31_s172 := ((w172 31).trans (((w168 31).trans (((w166.other 31 (by decide)).trans (((w162.other 31 (by decide)).trans (((w160.other 31 (by decide)).trans (((w156.other 31 (by decide)).trans (k31_s152))))))))))))
  have k20_s172 := ((w172 20).trans (((w168 20).trans (((w166.other 20 (by decide)).trans (((w162.other 20 (by decide)).trans (((w160.other 20 (by decide)).trans (((w156.other 20 (by decide)).trans (k20_s152))))))))))))
  have k22_s172 := ((w172 22).trans (((w168 22).trans (((w166.other 22 (by decide)).trans (((w162.other 22 (by decide)).trans (((w160.other 22 (by decide)).trans (((w156.other 22 (by decide)).trans (k22_s152))))))))))))
  have k23_s172 := ((w172 23).trans (((w168 23).trans (((w166.other 23 (by decide)).trans (((w162.other 23 (by decide)).trans (((w160.other 23 (by decide)).trans (((w156.other 23 (by decide)).trans (k23_s152))))))))))))
  have k5_s172 := ((w172 5).trans (((w168 5).trans (((w166.other 5 (by decide)).trans (((w162.other 5 (by decide)).trans (((w160.other 5 (by decide)).trans (((w156.other 5 (by decide)).trans (k5_s152))))))))))))
  have k7_s172 := ((w172 7).trans (((w168 7).trans (((w166.other 7 (by decide)).trans (g162v))))))
  have pr := (cellWrite he ok pn).toRead
  have mapped := inv.entries _ pi
  unfold bytes at mapped
  obtain ⟨s176,h176,l176,w176⟩ := op176 ha h172
  have g176v : s176.cpu.reg 28 = addr (8 * parent m a i) := by
    rw [w176.value,k7_s172,prod8]
  have b176 : s176.cpu.mem = s.cpu.mem := ((w176.mem).trans (b172))
  obtain ⟨s180,h180,l180,w180⟩ := op180 ha h176
  have g180v : s180.cpu.reg 28 = addr (cell a (parent m a i)) := by
    rw [w180.value,g176v,((w176.other 18 (by decide)).trans (k18_s172)),cellAdd]
  have b180 : s180.cpu.mem = s.cpu.mem := ((w180.mem).trans (b176))
  obtain ⟨s182,h182,l182,w182⟩ := op182 ha h180 pr (by rw [g180v];exact addAddr _ 0)
  have g182v : s182.cpu.reg 28 = addr (remap m a f (parent m a i)) := by
    rw [w182.value,b180,mapped]
  have b182 : s182.cpu.mem = s.cpu.mem := ((w182.mem).trans (b180))
  obtain ⟨s186,h186,l186,w186⟩ := op186 ha h182
  have b186 : s186.cpu.mem = s.cpu.mem := ((w186.mem).trans (b182))
  obtain ⟨s188,h188,l188,w188,m188⟩ := op188 ha h186 (remap m a f (parent m a i) = missing) (by
    rw [((w186.other 28 (by decide)).trans (g182v)),w186.value];exact addrEq (remapFit he pn) (by decide))
  have b188 : s188.cpu.mem = s.cpu.mem := ((m188).trans (b186))
  by_cases gone : remap m a f (parent m a i) = missing
  · rw [ite_eq_left gone] at h188
    have live : keep m a f i = false := by
      rw [recur];exact Bool.eq_false_iff.mpr (fun hl => (remap_live he pn).mpr hl gone)
    have k9_s188 := ((w188 9).trans (((w186.other 9 (by decide)).trans (((w182.other 9 (by decide)).trans (((w180.other 9 (by decide)).trans (((w176.other 9 (by decide)).trans (k9_s172))))))))))
    have k19_s188 := ((w188 19).trans (((w186.other 19 (by decide)).trans (((w182.other 19 (by decide)).trans (((w180.other 19 (by decide)).trans (((w176.other 19 (by decide)).trans (k19_s172))))))))))
    have k18_s188 := ((w188 18).trans (((w186.other 18 (by decide)).trans (((w182.other 18 (by decide)).trans (((w180.other 18 (by decide)).trans (((w176.other 18 (by decide)).trans (k18_s172))))))))))
    have k21_s188 := ((w188 21).trans (((w186.other 21 (by decide)).trans (((w182.other 21 (by decide)).trans (((w180.other 21 (by decide)).trans (((w176.other 21 (by decide)).trans (k21_s172))))))))))
    have k31_s188 := ((w188 31).trans (((w186.other 31 (by decide)).trans (((w182.other 31 (by decide)).trans (((w180.other 31 (by decide)).trans (((w176.other 31 (by decide)).trans (k31_s172))))))))))
    have k20_s188 := ((w188 20).trans (((w186.other 20 (by decide)).trans (((w182.other 20 (by decide)).trans (((w180.other 20 (by decide)).trans (((w176.other 20 (by decide)).trans (k20_s172))))))))))
    have k22_s188 := ((w188 22).trans (((w186.other 22 (by decide)).trans (((w182.other 22 (by decide)).trans (((w180.other 22 (by decide)).trans (((w176.other 22 (by decide)).trans (k22_s172))))))))))
    have k23_s188 := ((w188 23).trans (((w186.other 23 (by decide)).trans (((w182.other 23 (by decide)).trans (((w180.other 23 (by decide)).trans (((w176.other 23 (by decide)).trans (k23_s172))))))))))
    have k5_s188 := ((w188 5).trans (((w186.other 5 (by decide)).trans (((w182.other 5 (by decide)).trans (((w180.other 5 (by decide)).trans (((w176.other 5 (by decide)).trans (k5_s172))))))))))
    obtain ⟨s196,h196,l196,w196⟩ := op196 ha h188
    have g196v : s196.cpu.reg 6 = addr (8 * i) := by
      rw [w196.value,k22_s188,prod8]
    have b196 : s196.cpu.mem = s.cpu.mem := ((w196.mem).trans (b188))
    obtain ⟨s200,h200,l200,w200⟩ := op200 ha h196
    have g200v : s200.cpu.reg 6 = addr (cell a i) := by
      rw [w200.value,g196v,((w196.other 18 (by decide)).trans (k18_s188)),cellAdd]
    have b200 : s200.cpu.mem = s.cpu.mem := ((w200.mem).trans (b196))
    obtain ⟨s202,h202,l202,w202,write⟩ := op202 ha h200 ri (by rw [g200v];exact addAddr _ 0) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact ((w200.other 5 (by decide)).trans (((w196.other 5 (by decide)).trans (k5_s188)))))
    unfold bytes at write;rw [b200] at write
    obtain ⟨s206,h206,l206,w206⟩ := op206 ha h202
    have g206v : s206.cpu.reg 22 = addr (i+1) := by
      rw [w206.value,((w202 22).trans (((w200.other 22 (by decide)).trans (((w196.other 22 (by decide)).trans (k22_s188)))))),incAddr]
    have b206 : s206.cpu.mem = s202.cpu.mem := w206.mem
    obtain ⟨s208,h208,l208,w208,m208⟩ := op208 ha h206
    have b208 : s208.cpu.mem = s202.cpu.mem := ((m208).trans (b206))
    have nextRank : s208.cpu.reg 23 = addr (rank m a f (i+1)) := by
      rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w208 23).trans (((w206.other 23 (by decide)).trans (((w202 23).trans (((w200.other 23 (by decide)).trans (((w196.other 23 (by decide)).trans (k23_s188))))))))))
    have wrote : Stored (bytes s) (bytes s208) (cell a i) 8 (remap m a f i) := by
      unfold bytes;rw [b208];exact write
    refine ⟨s208,⟨h208,
      ((w208 9).trans (((w206.other 9 (by decide)).trans (((w202 9).trans (((w200.other 9 (by decide)).trans (((w196.other 9 (by decide)).trans (k9_s188)))))))))),
      ((w208 19).trans (((w206.other 19 (by decide)).trans (((w202 19).trans (((w200.other 19 (by decide)).trans (((w196.other 19 (by decide)).trans (k19_s188)))))))))),
      ((w208 18).trans (((w206.other 18 (by decide)).trans (((w202 18).trans (((w200.other 18 (by decide)).trans (((w196.other 18 (by decide)).trans (k18_s188)))))))))),
      ((w208 21).trans (((w206.other 21 (by decide)).trans (((w202 21).trans (((w200.other 21 (by decide)).trans (((w196.other 21 (by decide)).trans (k21_s188)))))))))),
      ((w208 31).trans (((w206.other 31 (by decide)).trans (((w202 31).trans (((w200.other 31 (by decide)).trans (((w196.other 31 (by decide)).trans (k31_s188)))))))))),
      ((w208 20).trans (((w206.other 20 (by decide)).trans (((w202 20).trans (((w200.other 20 (by decide)).trans (((w196.other 20 (by decide)).trans (k20_s188)))))))))),
      ((w208 22).trans (g206v)),
      nextRank⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low];exact (l142.join (l146.join (l148.join (l152.join (l156.join (l160.join (l162.join (l166.join (l168.join (l172.join (l176.join (l180.join (l182.join (l186.join (l188.join (l196.join (l200.join (l202.join (l206.join l208)))))))))))))))))))
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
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
  rw [ite_eq_right gone] at h188
  have live : keep m a f i = true := by
    rw [recur];exact (remap_live he pn).mp gone
  have k9_s188 := ((w188 9).trans (((w186.other 9 (by decide)).trans (((w182.other 9 (by decide)).trans (((w180.other 9 (by decide)).trans (((w176.other 9 (by decide)).trans (k9_s172))))))))))
  have k19_s188 := ((w188 19).trans (((w186.other 19 (by decide)).trans (((w182.other 19 (by decide)).trans (((w180.other 19 (by decide)).trans (((w176.other 19 (by decide)).trans (k19_s172))))))))))
  have k18_s188 := ((w188 18).trans (((w186.other 18 (by decide)).trans (((w182.other 18 (by decide)).trans (((w180.other 18 (by decide)).trans (((w176.other 18 (by decide)).trans (k18_s172))))))))))
  have k21_s188 := ((w188 21).trans (((w186.other 21 (by decide)).trans (((w182.other 21 (by decide)).trans (((w180.other 21 (by decide)).trans (((w176.other 21 (by decide)).trans (k21_s172))))))))))
  have k31_s188 := ((w188 31).trans (((w186.other 31 (by decide)).trans (((w182.other 31 (by decide)).trans (((w180.other 31 (by decide)).trans (((w176.other 31 (by decide)).trans (k31_s172))))))))))
  have k20_s188 := ((w188 20).trans (((w186.other 20 (by decide)).trans (((w182.other 20 (by decide)).trans (((w180.other 20 (by decide)).trans (((w176.other 20 (by decide)).trans (k20_s172))))))))))
  have k22_s188 := ((w188 22).trans (((w186.other 22 (by decide)).trans (((w182.other 22 (by decide)).trans (((w180.other 22 (by decide)).trans (((w176.other 22 (by decide)).trans (k22_s172))))))))))
  have k23_s188 := ((w188 23).trans (((w186.other 23 (by decide)).trans (((w182.other 23 (by decide)).trans (((w180.other 23 (by decide)).trans (((w176.other 23 (by decide)).trans (k23_s172))))))))))
  have k5_s188 := ((w188 5).trans (((w186.other 5 (by decide)).trans (((w182.other 5 (by decide)).trans (((w180.other 5 (by decide)).trans (((w176.other 5 (by decide)).trans (k5_s172))))))))))
  obtain ⟨s192,h192,l192,w192⟩ := op192 ha h188
  have g192v : s192.cpu.reg 5 = addr (rank m a f i) := by
    rw [w192.value,k23_s188]
  have b192 : s192.cpu.mem = s.cpu.mem := ((w192.mem).trans (b188))
  obtain ⟨s194,h194,l194,w194⟩ := op194 ha h192
  have g194v : s194.cpu.reg 23 = addr (rank m a f i+1) := by
    rw [w194.value,((w192.other 23 (by decide)).trans (k23_s188)),incAddr]
  have b194 : s194.cpu.mem = s.cpu.mem := ((w194.mem).trans (b192))
  obtain ⟨s196,h196,l196,w196⟩ := op196 ha h194
  have g196v : s196.cpu.reg 6 = addr (8 * i) := by
    rw [w196.value,((w194.other 22 (by decide)).trans (((w192.other 22 (by decide)).trans (k22_s188)))),prod8]
  have b196 : s196.cpu.mem = s.cpu.mem := ((w196.mem).trans (b194))
  obtain ⟨s200,h200,l200,w200⟩ := op200 ha h196
  have g200v : s200.cpu.reg 6 = addr (cell a i) := by
    rw [w200.value,g196v,((w196.other 18 (by decide)).trans (((w194.other 18 (by decide)).trans (((w192.other 18 (by decide)).trans (k18_s188)))))),cellAdd]
  have b200 : s200.cpu.mem = s.cpu.mem := ((w200.mem).trans (b196))
  obtain ⟨s202,h202,l202,w202,write⟩ := op202 ha h200 ri (by rw [g200v];exact addAddr _ 0) bound (by simp only [remap,ite_eq_left hi,live,Bool.false_eq_true,ite_false,ite_true];exact ((w200.other 5 (by decide)).trans (((w196.other 5 (by decide)).trans (((w194.other 5 (by decide)).trans (g192v)))))))
  unfold bytes at write;rw [b200] at write
  obtain ⟨s206,h206,l206,w206⟩ := op206 ha h202
  have g206v : s206.cpu.reg 22 = addr (i+1) := by
    rw [w206.value,((w202 22).trans (((w200.other 22 (by decide)).trans (((w196.other 22 (by decide)).trans (((w194.other 22 (by decide)).trans (((w192.other 22 (by decide)).trans (k22_s188)))))))))),incAddr]
  have b206 : s206.cpu.mem = s202.cpu.mem := w206.mem
  obtain ⟨s208,h208,l208,w208,m208⟩ := op208 ha h206
  have b208 : s208.cpu.mem = s202.cpu.mem := ((m208).trans (b206))
  have nextRank : s208.cpu.reg 23 = addr (rank m a f (i+1)) := by
    rw [rank];simp only [live,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero];exact ((w208 23).trans (((w206.other 23 (by decide)).trans (((w202 23).trans (((w200.other 23 (by decide)).trans (((w196.other 23 (by decide)).trans (g194v))))))))))
  have wrote : Stored (bytes s) (bytes s208) (cell a i) 8 (remap m a f i) := by
    unfold bytes;rw [b208];exact write
  refine ⟨s208,⟨h208,
    ((w208 9).trans (((w206.other 9 (by decide)).trans (((w202 9).trans (((w200.other 9 (by decide)).trans (((w196.other 9 (by decide)).trans (((w194.other 9 (by decide)).trans (((w192.other 9 (by decide)).trans (k9_s188)))))))))))))),
    ((w208 19).trans (((w206.other 19 (by decide)).trans (((w202 19).trans (((w200.other 19 (by decide)).trans (((w196.other 19 (by decide)).trans (((w194.other 19 (by decide)).trans (((w192.other 19 (by decide)).trans (k19_s188)))))))))))))),
    ((w208 18).trans (((w206.other 18 (by decide)).trans (((w202 18).trans (((w200.other 18 (by decide)).trans (((w196.other 18 (by decide)).trans (((w194.other 18 (by decide)).trans (((w192.other 18 (by decide)).trans (k18_s188)))))))))))))),
    ((w208 21).trans (((w206.other 21 (by decide)).trans (((w202 21).trans (((w200.other 21 (by decide)).trans (((w196.other 21 (by decide)).trans (((w194.other 21 (by decide)).trans (((w192.other 21 (by decide)).trans (k21_s188)))))))))))))),
    ((w208 31).trans (((w206.other 31 (by decide)).trans (((w202 31).trans (((w200.other 31 (by decide)).trans (((w196.other 31 (by decide)).trans (((w194.other 31 (by decide)).trans (((w192.other 31 (by decide)).trans (k31_s188)))))))))))))),
    ((w208 20).trans (((w206.other 20 (by decide)).trans (((w202 20).trans (((w200.other 20 (by decide)).trans (((w196.other 20 (by decide)).trans (((w194.other 20 (by decide)).trans (((w192.other 20 (by decide)).trans (k20_s188)))))))))))))),
    ((w208 22).trans (g206v)),
    nextRank⟩,?_,wrote⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low];exact (l142.join (l146.join (l148.join (l152.join (l156.join (l160.join (l162.join (l166.join (l168.join (l172.join (l176.join (l180.join (l182.join (l186.join (l188.join (l192.join (l194.join (l196.join (l200.join (l202.join (l206.join l208)))))))))))))))))))))
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,mark,live,Bool.false_eq_true,ite_false,ite_true,ite_eq_right early,ite_eq_right eqf,ite_eq_right miss,ite_eq_right low]
    apply localSafe
    all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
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

end Lantern.Proofs.RISCV64.StorePrune
