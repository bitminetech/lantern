import LanternProofs.RISCV64.StorePrune.Piece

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
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem runPositions {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hf : f ≤ i) (hi : i < a.blocks) (start : (backend e m a).copying f i s)
    (inv : Rows m (bytes s) a f i) (live : keep m a f i) :
    ∃ t, Linked e m a f i (rank m a f i) t ∧
      Piece e a s t ([quiet e 212, quiet e 216, quiet e 220, rwEvent e 222 false (cell a i) 8, quiet e 226, quiet e 228, quiet e 232, quiet e 236, quiet e 238, quiet e 242, quiet e 244, quiet e 246] ++ (if i = f then [] else [rwEvent e 250 false (row a i+80) 8, quiet e 254, quiet e 256, rwEvent e 258 false (cell a (parent m a i)) 8])) 16 ∧ bytes t = bytes s := by
  obtain ⟨h,g9,g19,g18,g21,g31,g20,g22,g23⟩ := start
  obtain ⟨s212,h212,l212,w212,m212⟩ := op212 ha h (False) (by
    rw [g19,g22,asNat (blocksFit he),asNat (Nat.lt_trans hi (blocksFit he))];exact iff_false_intro (Nat.not_le.mpr hi))
  have b212 : s212.cpu.mem = s.cpu.mem := m212
  rw [ite_false] at h212
  have read := (cellWrite he ok hi).toRead
  have val := inv.entries i hi
  rw [remap,ite_eq_left hi,ite_eq_left live] at val
  unfold bytes at val
  obtain ⟨s216,h216,l216,w216⟩ := op216 ha h212
  have g216v : s216.cpu.reg 5 = addr (8 * i) := by
    rw [w216.value,((w212 22).trans (g22)),prod8]
  have b216 : s216.cpu.mem = s.cpu.mem := ((w216.mem).trans (b212))
  obtain ⟨s220,h220,l220,w220⟩ := op220 ha h216
  have g220v : s220.cpu.reg 5 = addr (cell a i) := by
    rw [w220.value,g216v,((w216.other 18 (by decide)).trans (((w212 18).trans (g18)))),cellAdd]
  have b220 : s220.cpu.mem = s.cpu.mem := ((w220.mem).trans (b216))
  obtain ⟨s222,h222,l222,w222⟩ := op222 ha h220 read (by rw [g220v];exact addAddr _ 0)
  have g222v : s222.cpu.reg 5 = addr (rank m a f i) := by
    rw [w222.value,b220,val]
  have b222 : s222.cpu.mem = s.cpu.mem := ((w222.mem).trans (b220))
  obtain ⟨s226,h226,l226,w226⟩ := op226 ha h222
  have b226 : s226.cpu.mem = s.cpu.mem := ((w226.mem).trans (b222))
  have sm : rank m a f i < missing := Nat.lt_of_le_of_lt (rank_le _ _ _ _) (Nat.lt_trans hi (counts he).1)
  obtain ⟨s228,h228,l228,w228,m228⟩ := op228 ha h226 (False) (by
    rw [((w226.other 5 (by decide)).trans (g222v)),w226.value];exact iff_false_intro (fun bad => Nat.ne_of_lt sm ((addrEq (x:=rank m a f i) (p:=missing) (Nat.lt_trans sm (by decide)) (by decide)).mp bad)))
  have b228 : s228.cpu.mem = s.cpu.mem := ((m228).trans (b226))
  rw [ite_false] at h228
  have k9_s228 := ((w228 9).trans (((w226.other 9 (by decide)).trans (((w222.other 9 (by decide)).trans (((w220.other 9 (by decide)).trans (((w216.other 9 (by decide)).trans (((w212 9).trans (g9))))))))))))
  have k19_s228 := ((w228 19).trans (((w226.other 19 (by decide)).trans (((w222.other 19 (by decide)).trans (((w220.other 19 (by decide)).trans (((w216.other 19 (by decide)).trans (((w212 19).trans (g19))))))))))))
  have k18_s228 := ((w228 18).trans (((w226.other 18 (by decide)).trans (((w222.other 18 (by decide)).trans (((w220.other 18 (by decide)).trans (((w216.other 18 (by decide)).trans (((w212 18).trans (g18))))))))))))
  have k21_s228 := ((w228 21).trans (((w226.other 21 (by decide)).trans (((w222.other 21 (by decide)).trans (((w220.other 21 (by decide)).trans (((w216.other 21 (by decide)).trans (((w212 21).trans (g21))))))))))))
  have k31_s228 := ((w228 31).trans (((w226.other 31 (by decide)).trans (((w222.other 31 (by decide)).trans (((w220.other 31 (by decide)).trans (((w216.other 31 (by decide)).trans (((w212 31).trans (g31))))))))))))
  have k20_s228 := ((w228 20).trans (((w226.other 20 (by decide)).trans (((w222.other 20 (by decide)).trans (((w220.other 20 (by decide)).trans (((w216.other 20 (by decide)).trans (((w212 20).trans (g20))))))))))))
  have k22_s228 := ((w228 22).trans (((w226.other 22 (by decide)).trans (((w222.other 22 (by decide)).trans (((w220.other 22 (by decide)).trans (((w216.other 22 (by decide)).trans (((w212 22).trans (g22))))))))))))
  have k23_s228 := ((w228 23).trans (((w226.other 23 (by decide)).trans (((w222.other 23 (by decide)).trans (((w220.other 23 (by decide)).trans (((w216.other 23 (by decide)).trans (((w212 23).trans (g23))))))))))))
  have k5_s228 := ((w228 5).trans (((w226.other 5 (by decide)).trans (g222v))))
  obtain ⟨s232,h232,l232,w232⟩ := op232 ha h228 k31_s228
  have g232v : s232.cpu.reg 6 = addr ((i) * stride a.preset) := by
    rw [w232.value,k22_s228,k31_s228,multAddr]
  have b232 : s232.cpu.mem = s.cpu.mem := ((w232.mem).trans (b228))
  obtain ⟨s236,h236,l236,w236⟩ := op236 ha h232
  have g236v : s236.cpu.reg 6 = addr (row a (i)) := by
    rw [w236.value,g232v,((w232.other 21 (by decide)).trans (k21_s228)),BitVec.add_comm,addAddr,row]
  have b236 : s236.cpu.mem = s.cpu.mem := ((w236.mem).trans (b232))
  obtain ⟨s238,h238,l238,w238⟩ := op238 ha h236 ((w236.other 31 (by decide)).trans (((w232.other 31 (by decide)).trans (k31_s228))))
  have g238v : s238.cpu.reg 7 = addr ((rank m a f i) * stride a.preset) := by
    rw [w238.value,((w236.other 5 (by decide)).trans (((w232.other 5 (by decide)).trans (k5_s228)))),((w236.other 31 (by decide)).trans (((w232.other 31 (by decide)).trans (k31_s228)))),multAddr]
  have b238 : s238.cpu.mem = s.cpu.mem := ((w238.mem).trans (b236))
  obtain ⟨s242,h242,l242,w242⟩ := op242 ha h238
  have g242v : s242.cpu.reg 7 = addr (row a (rank m a f i)) := by
    rw [w242.value,g238v,((w238.other 21 (by decide)).trans (((w236.other 21 (by decide)).trans (((w232.other 21 (by decide)).trans (k21_s228)))))),BitVec.add_comm,addAddr,row]
  have b242 : s242.cpu.mem = s.cpu.mem := ((w242.mem).trans (b238))
  obtain ⟨s244,h244,l244,w244⟩ := op244 ha h242
  have b244 : s244.cpu.mem = s.cpu.mem := ((w244.mem).trans (b242))
  have lt := Nat.lt_trans hi (blocksFit he)
  obtain ⟨s246,h246,l246,w246,m246⟩ := op246 ha h244 (i = f) (by
    rw [((w244.other 22 (by decide)).trans (((w242.other 22 (by decide)).trans (((w238.other 22 (by decide)).trans (((w236.other 22 (by decide)).trans (((w232.other 22 (by decide)).trans (k22_s228)))))))))),((w244.other 20 (by decide)).trans (((w242.other 20 (by decide)).trans (((w238.other 20 (by decide)).trans (((w236.other 20 (by decide)).trans (((w232.other 20 (by decide)).trans (k20_s228))))))))))];exact addrEq lt (Nat.lt_of_le_of_lt hf lt))
  have b246 : s246.cpu.mem = s.cpu.mem := ((m246).trans (b244))
  by_cases same : i = f
  · rw [ite_eq_left same] at h246
    have parentReg : s246.cpu.reg 28 = addr (parentIndex m a f i) := by
      rw [parentIndex,ite_eq_left same];exact ((w246 28).trans (w244.value))
    refine ⟨s246,⟨h246,
      ((w246 9).trans (((w244.other 9 (by decide)).trans (((w242.other 9 (by decide)).trans (((w238.other 9 (by decide)).trans (((w236.other 9 (by decide)).trans (((w232.other 9 (by decide)).trans (k9_s228)))))))))))),
      ((w246 19).trans (((w244.other 19 (by decide)).trans (((w242.other 19 (by decide)).trans (((w238.other 19 (by decide)).trans (((w236.other 19 (by decide)).trans (((w232.other 19 (by decide)).trans (k19_s228)))))))))))),
      ((w246 18).trans (((w244.other 18 (by decide)).trans (((w242.other 18 (by decide)).trans (((w238.other 18 (by decide)).trans (((w236.other 18 (by decide)).trans (((w232.other 18 (by decide)).trans (k18_s228)))))))))))),
      ((w246 21).trans (((w244.other 21 (by decide)).trans (((w242.other 21 (by decide)).trans (((w238.other 21 (by decide)).trans (((w236.other 21 (by decide)).trans (((w232.other 21 (by decide)).trans (k21_s228)))))))))))),
      ((w246 31).trans (((w244.other 31 (by decide)).trans (((w242.other 31 (by decide)).trans (((w238.other 31 (by decide)).trans (((w236.other 31 (by decide)).trans (((w232.other 31 (by decide)).trans (k31_s228)))))))))))),
      ((w246 20).trans (((w244.other 20 (by decide)).trans (((w242.other 20 (by decide)).trans (((w238.other 20 (by decide)).trans (((w236.other 20 (by decide)).trans (((w232.other 20 (by decide)).trans (k20_s228)))))))))))),
      ((w246 22).trans (((w244.other 22 (by decide)).trans (((w242.other 22 (by decide)).trans (((w238.other 22 (by decide)).trans (((w236.other 22 (by decide)).trans (((w232.other 22 (by decide)).trans (k22_s228)))))))))))),
      ((w246 23).trans (((w244.other 23 (by decide)).trans (((w242.other 23 (by decide)).trans (((w238.other 23 (by decide)).trans (((w236.other 23 (by decide)).trans (((w232.other 23 (by decide)).trans (k23_s228)))))))))))),
      ((w246 7).trans (((w244.other 7 (by decide)).trans (g242v)))),
      parentReg,
      ((w246 6).trans (((w244.other 6 (by decide)).trans (((w242.other 6 (by decide)).trans (((w238.other 6 (by decide)).trans (g236v))))))))⟩,?_,by unfold bytes;rw [b246]⟩
    constructor
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left same];exact (l212.join (l216.join (l220.join (l222.join (l226.join (l228.join (l232.join (l236.join (l238.join (l242.join (l244.join l246)))))))))))
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left same]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed read
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left same,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b246]
  rw [ite_eq_right same] at h246
  have pi := (parentLive he hi same live).2.1
  have rp : Read a (row a i+80) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have pr := (cellWrite he ok (Nat.lt_trans pi hi)).toRead
  have parentWord : u64At (bytes s) (row a i+80) = parent m a i :=
    Rows.read he inv hi (by decide) (Nat.le_trans (by decide) (stride_bounds _).1)
  have mapped := inv.entries _ (Nat.lt_trans pi hi)
  unfold bytes at parentWord mapped
  obtain ⟨s250,h250,l250,w250⟩ := op250 ha h246 rp (by rw [((w246 6).trans (((w244.other 6 (by decide)).trans (((w242.other 6 (by decide)).trans (((w238.other 6 (by decide)).trans (g236v))))))))];exact addAddr _ 80)
  have g250v : s250.cpu.reg 29 = addr (parent m a i) := by
    rw [w250.value,b246,parentWord]
  have b250 : s250.cpu.mem = s.cpu.mem := ((w250.mem).trans (b246))
  obtain ⟨s254,h254,l254,w254⟩ := op254 ha h250
  have g254v : s254.cpu.reg 29 = addr (8 * parent m a i) := by
    rw [w254.value,g250v,prod8]
  have b254 : s254.cpu.mem = s.cpu.mem := ((w254.mem).trans (b250))
  obtain ⟨s256,h256,l256,w256⟩ := op256 ha h254
  have g256v : s256.cpu.reg 29 = addr (cell a (parent m a i)) := by
    rw [w256.value,g254v,((w254.other 18 (by decide)).trans (((w250.other 18 (by decide)).trans (((w246 18).trans (((w244.other 18 (by decide)).trans (((w242.other 18 (by decide)).trans (((w238.other 18 (by decide)).trans (((w236.other 18 (by decide)).trans (((w232.other 18 (by decide)).trans (k18_s228)))))))))))))))),cellAdd]
  have b256 : s256.cpu.mem = s.cpu.mem := ((w256.mem).trans (b254))
  obtain ⟨s258,h258,l258,w258⟩ := op258 ha h256 pr (by rw [g256v];exact addAddr _ 0)
  have g258v : s258.cpu.reg 28 = addr (remap m a f (parent m a i)) := by
    rw [w258.value,b256,mapped]
  have b258 : s258.cpu.mem = s.cpu.mem := ((w258.mem).trans (b256))
  have parentReg : s258.cpu.reg 28 = addr (parentIndex m a f i) := by
    rw [parentIndex,ite_eq_right same];exact g258v
  refine ⟨s258,⟨h258,
    ((w258.other 9 (by decide)).trans (((w256.other 9 (by decide)).trans (((w254.other 9 (by decide)).trans (((w250.other 9 (by decide)).trans (((w246 9).trans (((w244.other 9 (by decide)).trans (((w242.other 9 (by decide)).trans (((w238.other 9 (by decide)).trans (((w236.other 9 (by decide)).trans (((w232.other 9 (by decide)).trans (k9_s228)))))))))))))))))))),
    ((w258.other 19 (by decide)).trans (((w256.other 19 (by decide)).trans (((w254.other 19 (by decide)).trans (((w250.other 19 (by decide)).trans (((w246 19).trans (((w244.other 19 (by decide)).trans (((w242.other 19 (by decide)).trans (((w238.other 19 (by decide)).trans (((w236.other 19 (by decide)).trans (((w232.other 19 (by decide)).trans (k19_s228)))))))))))))))))))),
    ((w258.other 18 (by decide)).trans (((w256.other 18 (by decide)).trans (((w254.other 18 (by decide)).trans (((w250.other 18 (by decide)).trans (((w246 18).trans (((w244.other 18 (by decide)).trans (((w242.other 18 (by decide)).trans (((w238.other 18 (by decide)).trans (((w236.other 18 (by decide)).trans (((w232.other 18 (by decide)).trans (k18_s228)))))))))))))))))))),
    ((w258.other 21 (by decide)).trans (((w256.other 21 (by decide)).trans (((w254.other 21 (by decide)).trans (((w250.other 21 (by decide)).trans (((w246 21).trans (((w244.other 21 (by decide)).trans (((w242.other 21 (by decide)).trans (((w238.other 21 (by decide)).trans (((w236.other 21 (by decide)).trans (((w232.other 21 (by decide)).trans (k21_s228)))))))))))))))))))),
    ((w258.other 31 (by decide)).trans (((w256.other 31 (by decide)).trans (((w254.other 31 (by decide)).trans (((w250.other 31 (by decide)).trans (((w246 31).trans (((w244.other 31 (by decide)).trans (((w242.other 31 (by decide)).trans (((w238.other 31 (by decide)).trans (((w236.other 31 (by decide)).trans (((w232.other 31 (by decide)).trans (k31_s228)))))))))))))))))))),
    ((w258.other 20 (by decide)).trans (((w256.other 20 (by decide)).trans (((w254.other 20 (by decide)).trans (((w250.other 20 (by decide)).trans (((w246 20).trans (((w244.other 20 (by decide)).trans (((w242.other 20 (by decide)).trans (((w238.other 20 (by decide)).trans (((w236.other 20 (by decide)).trans (((w232.other 20 (by decide)).trans (k20_s228)))))))))))))))))))),
    ((w258.other 22 (by decide)).trans (((w256.other 22 (by decide)).trans (((w254.other 22 (by decide)).trans (((w250.other 22 (by decide)).trans (((w246 22).trans (((w244.other 22 (by decide)).trans (((w242.other 22 (by decide)).trans (((w238.other 22 (by decide)).trans (((w236.other 22 (by decide)).trans (((w232.other 22 (by decide)).trans (k22_s228)))))))))))))))))))),
    ((w258.other 23 (by decide)).trans (((w256.other 23 (by decide)).trans (((w254.other 23 (by decide)).trans (((w250.other 23 (by decide)).trans (((w246 23).trans (((w244.other 23 (by decide)).trans (((w242.other 23 (by decide)).trans (((w238.other 23 (by decide)).trans (((w236.other 23 (by decide)).trans (((w232.other 23 (by decide)).trans (k23_s228)))))))))))))))))))),
    ((w258.other 7 (by decide)).trans (((w256.other 7 (by decide)).trans (((w254.other 7 (by decide)).trans (((w250.other 7 (by decide)).trans (((w246 7).trans (((w244.other 7 (by decide)).trans (g242v)))))))))))),
    parentReg,
    ((w258.other 6 (by decide)).trans (((w256.other 6 (by decide)).trans (((w254.other 6 (by decide)).trans (((w250.other 6 (by decide)).trans (((w246 6).trans (((w244.other 6 (by decide)).trans (((w242.other 6 (by decide)).trans (((w238.other 6 (by decide)).trans (g236v))))))))))))))))⟩,?_,by unfold bytes;rw [b258]⟩
  constructor
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right same];exact (l212.join (l216.join (l220.join (l222.join (l226.join (l228.join (l232.join (l236.join (l238.join (l242.join (l244.join (l246.join (l250.join (l254.join (l256.join l258)))))))))))))))
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right same]
    apply localSafe
    all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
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
  · intro x _;unfold bytes;rw [b258]

end Lantern.Proofs.RISCV64.StorePrune
