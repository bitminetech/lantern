import LanternProofs.RISCV64.StorePrune.ScanOps
import LanternProofs.StorePrune.Match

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


theorem runScan (ha : Admitted e m a) (he : Entry m a) (hi : i < a.blocks)
    (start : (backend e m a).scan (i+1) s) (mem : Unchanged m (bytes s) a) :
    ∃ t, (if root m a i = finalized m a then (backend e m a).hit i t else (backend e m a).scan i t) ∧
      Block e a s t [.scan i (matched m a i)] 18 ∧ bytes t = bytes s := by
  obtain ⟨h,g9,g19,g18,g21,g31,g20,g12,g13,g14,g15⟩ := start
  obtain ⟨s94,h94,l94,w94,m94⟩ := op94 ha h (False) (by
    rw [g20];exact iff_false_intro (nonzeroIndex he hi))
  have b94 : s94.cpu.mem = s.cpu.mem := m94
  rw [ite_false] at h94
  obtain ⟨s98,h98,l98,w98⟩ := op98 ha h94
  have g98v : s98.cpu.reg 20 = addr (i) := by
    rw [w98.value,((w94 20).trans (g20)),prevIndex]
  have b98 : s98.cpu.mem = s.cpu.mem := ((w98.mem).trans (b94))
  obtain ⟨s100,h100,l100,w100⟩ := op100 ha h98 ((w98.other 31 (by decide)).trans (((w94 31).trans (g31))))
  have g100v : s100.cpu.reg 5 = addr (i*stride a.preset) := by
    rw [w100.value,g98v,((w98.other 31 (by decide)).trans (((w94 31).trans (g31)))),multAddr]
  have b100 : s100.cpu.mem = s.cpu.mem := ((w100.mem).trans (b98))
  obtain ⟨s104,h104,l104,w104⟩ := op104 ha h100
  have g104v : s104.cpu.reg 5 = addr (row a i) := by
    rw [w104.value,g100v,((w100.other 21 (by decide)).trans (((w98.other 21 (by decide)).trans (((w94 21).trans (g21)))))),BitVec.add_comm,addAddr,row]
  have b104 : s104.cpu.mem = s.cpu.mem := ((w104.mem).trans (b100))
  have prior0 : 0 ≤ matched m a i := Nat.zero_le _
  have k9_s104 := ((w104.other 9 (by decide)).trans (((w100.other 9 (by decide)).trans (((w98.other 9 (by decide)).trans (((w94 9).trans (g9))))))))
  have k19_s104 := ((w104.other 19 (by decide)).trans (((w100.other 19 (by decide)).trans (((w98.other 19 (by decide)).trans (((w94 19).trans (g19))))))))
  have k18_s104 := ((w104.other 18 (by decide)).trans (((w100.other 18 (by decide)).trans (((w98.other 18 (by decide)).trans (((w94 18).trans (g18))))))))
  have k21_s104 := ((w104.other 21 (by decide)).trans (((w100.other 21 (by decide)).trans (((w98.other 21 (by decide)).trans (((w94 21).trans (g21))))))))
  have k31_s104 := ((w104.other 31 (by decide)).trans (((w100.other 31 (by decide)).trans (((w98.other 31 (by decide)).trans (((w94 31).trans (g31))))))))
  have k20_s104 := ((w104.other 20 (by decide)).trans (((w100.other 20 (by decide)).trans (g98v))))
  have k12_s104 := ((w104.other 12 (by decide)).trans (((w100.other 12 (by decide)).trans (((w98.other 12 (by decide)).trans (((w94 12).trans (g12))))))))
  have k13_s104 := ((w104.other 13 (by decide)).trans (((w100.other 13 (by decide)).trans (((w98.other 13 (by decide)).trans (((w94 13).trans (g13))))))))
  have k14_s104 := ((w104.other 14 (by decide)).trans (((w100.other 14 (by decide)).trans (((w98.other 14 (by decide)).trans (((w94 14).trans (g14))))))))
  have k15_s104 := ((w104.other 15 (by decide)).trans (((w100.other 15 (by decide)).trans (((w98.other 15 (by decide)).trans (((w94 15).trans (g15))))))))
  have r0w : Read a (row a i+0) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z0w : u64At (bytes s) (row a i+0) = u64At m (row a i+0) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z0w
  obtain ⟨s106,h106,l106,w106⟩ := op106 ha h104 r0w (by rw [g104v];exact addAddr _ 0)
  have g106v : s106.cpu.reg 6 = addr (u64At m (row a i+0)) := by
    rw [w106.value,b104,z0w]
  have b106 : s106.cpu.mem = s.cpu.mem := ((w106.mem).trans (b104))
  obtain ⟨s110,h110,l110,w110,m110⟩ := op110 ha h106 (matched m a i < 1) (by
    rw [g106v,((w106.other 12 (by decide)).trans (k12_s104))];exact limb1_0 prior0)
  have b110 : s110.cpu.mem = s.cpu.mem := ((m110).trans (b106))
  by_cases stop1 : matched m a i < 1
  · rw [ite_eq_left stop1] at h110
    have miss : root m a i ≠ finalized m a := mt matches_root.mpr (by omega)
    simp only [ite_eq_right miss]
    have first : matched m a i = 0 := by omega
    refine ⟨s110,⟨h110,
      ((w110 9).trans (((w106.other 9 (by decide)).trans (k9_s104)))),
      ((w110 19).trans (((w106.other 19 (by decide)).trans (k19_s104)))),
      ((w110 18).trans (((w106.other 18 (by decide)).trans (k18_s104)))),
      ((w110 21).trans (((w106.other 21 (by decide)).trans (k21_s104)))),
      ((w110 31).trans (((w106.other 31 (by decide)).trans (k31_s104)))),
      ((w110 20).trans (((w106.other 20 (by decide)).trans (k20_s104)))),
      ((w110 12).trans (((w106.other 12 (by decide)).trans (k12_s104)))),
      ((w110 13).trans (((w106.other 13 (by decide)).trans (k13_s104)))),
      ((w110 14).trans (((w106.other 14 (by decide)).trans (k14_s104)))),
      ((w110 15).trans (((w106.other 15 (by decide)).trans (k15_s104))))⟩,?_,by unfold bytes;rw [b110]⟩
    constructor
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte];exact (((((l94.join l98).join l100).join l104).join l106).join l110)
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed r0w
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte,List.length_cons,List.length_nil]
    · intro x _;unfold bytes;rw [b110]
  rw [ite_eq_right stop1] at h110
  have prior1 := Nat.le_of_not_gt stop1
  have k9_s110 := ((w110 9).trans (((w106.other 9 (by decide)).trans (k9_s104))))
  have k19_s110 := ((w110 19).trans (((w106.other 19 (by decide)).trans (k19_s104))))
  have k18_s110 := ((w110 18).trans (((w106.other 18 (by decide)).trans (k18_s104))))
  have k21_s110 := ((w110 21).trans (((w106.other 21 (by decide)).trans (k21_s104))))
  have k31_s110 := ((w110 31).trans (((w106.other 31 (by decide)).trans (k31_s104))))
  have k20_s110 := ((w110 20).trans (((w106.other 20 (by decide)).trans (k20_s104))))
  have k12_s110 := ((w110 12).trans (((w106.other 12 (by decide)).trans (k12_s104))))
  have k13_s110 := ((w110 13).trans (((w106.other 13 (by decide)).trans (k13_s104))))
  have k14_s110 := ((w110 14).trans (((w106.other 14 (by decide)).trans (k14_s104))))
  have k15_s110 := ((w110 15).trans (((w106.other 15 (by decide)).trans (k15_s104))))
  have k5_s110 := ((w110 5).trans (((w106.other 5 (by decide)).trans (g104v))))
  have r1w : Read a (row a i+8) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z1w : u64At (bytes s) (row a i+8) = u64At m (row a i+8) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z1w
  obtain ⟨s114,h114,l114,w114⟩ := op114 ha h110 r1w (by rw [k5_s110];exact addAddr _ 8)
  have g114v : s114.cpu.reg 6 = addr (u64At m (row a i+8)) := by
    rw [w114.value,b110,z1w]
  have b114 : s114.cpu.mem = s.cpu.mem := ((w114.mem).trans (b110))
  obtain ⟨s118,h118,l118,w118,m118⟩ := op118 ha h114 (matched m a i < 2) (by
    rw [g114v,((w114.other 13 (by decide)).trans (k13_s110))];exact limb1_1 prior1)
  have b118 : s118.cpu.mem = s.cpu.mem := ((m118).trans (b114))
  by_cases stop2 : matched m a i < 2
  · rw [ite_eq_left stop2] at h118
    have miss : root m a i ≠ finalized m a := mt matches_root.mpr (by omega)
    simp only [ite_eq_right miss]
    have first : matched m a i = 1 := by omega
    refine ⟨s118,⟨h118,
      ((w118 9).trans (((w114.other 9 (by decide)).trans (k9_s110)))),
      ((w118 19).trans (((w114.other 19 (by decide)).trans (k19_s110)))),
      ((w118 18).trans (((w114.other 18 (by decide)).trans (k18_s110)))),
      ((w118 21).trans (((w114.other 21 (by decide)).trans (k21_s110)))),
      ((w118 31).trans (((w114.other 31 (by decide)).trans (k31_s110)))),
      ((w118 20).trans (((w114.other 20 (by decide)).trans (k20_s110)))),
      ((w118 12).trans (((w114.other 12 (by decide)).trans (k12_s110)))),
      ((w118 13).trans (((w114.other 13 (by decide)).trans (k13_s110)))),
      ((w118 14).trans (((w114.other 14 (by decide)).trans (k14_s110)))),
      ((w118 15).trans (((w114.other 15 (by decide)).trans (k15_s110))))⟩,?_,by unfold bytes;rw [b118]⟩
    constructor
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte];exact (((((((l94.join l98).join l100).join l104).join l106).join l110).join l114).join l118)
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed r0w
        | with_reducible exact readAllowed r1w
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte,List.length_cons,List.length_nil]
    · intro x _;unfold bytes;rw [b118]
  rw [ite_eq_right stop2] at h118
  have prior2 := Nat.le_of_not_gt stop2
  have k9_s118 := ((w118 9).trans (((w114.other 9 (by decide)).trans (k9_s110))))
  have k19_s118 := ((w118 19).trans (((w114.other 19 (by decide)).trans (k19_s110))))
  have k18_s118 := ((w118 18).trans (((w114.other 18 (by decide)).trans (k18_s110))))
  have k21_s118 := ((w118 21).trans (((w114.other 21 (by decide)).trans (k21_s110))))
  have k31_s118 := ((w118 31).trans (((w114.other 31 (by decide)).trans (k31_s110))))
  have k20_s118 := ((w118 20).trans (((w114.other 20 (by decide)).trans (k20_s110))))
  have k12_s118 := ((w118 12).trans (((w114.other 12 (by decide)).trans (k12_s110))))
  have k13_s118 := ((w118 13).trans (((w114.other 13 (by decide)).trans (k13_s110))))
  have k14_s118 := ((w118 14).trans (((w114.other 14 (by decide)).trans (k14_s110))))
  have k15_s118 := ((w118 15).trans (((w114.other 15 (by decide)).trans (k15_s110))))
  have k5_s118 := ((w118 5).trans (((w114.other 5 (by decide)).trans (k5_s110))))
  have r2w : Read a (row a i+16) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z2w : u64At (bytes s) (row a i+16) = u64At m (row a i+16) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z2w
  obtain ⟨s122,h122,l122,w122⟩ := op122 ha h118 r2w (by rw [k5_s118];exact addAddr _ 16)
  have g122v : s122.cpu.reg 6 = addr (u64At m (row a i+16)) := by
    rw [w122.value,b118,z2w]
  have b122 : s122.cpu.mem = s.cpu.mem := ((w122.mem).trans (b118))
  obtain ⟨s126,h126,l126,w126,m126⟩ := op126 ha h122 (matched m a i < 3) (by
    rw [g122v,((w122.other 14 (by decide)).trans (k14_s118))];exact limb1_2 prior2)
  have b126 : s126.cpu.mem = s.cpu.mem := ((m126).trans (b122))
  by_cases stop3 : matched m a i < 3
  · rw [ite_eq_left stop3] at h126
    have miss : root m a i ≠ finalized m a := mt matches_root.mpr (by omega)
    simp only [ite_eq_right miss]
    have first : matched m a i = 2 := by omega
    refine ⟨s126,⟨h126,
      ((w126 9).trans (((w122.other 9 (by decide)).trans (k9_s118)))),
      ((w126 19).trans (((w122.other 19 (by decide)).trans (k19_s118)))),
      ((w126 18).trans (((w122.other 18 (by decide)).trans (k18_s118)))),
      ((w126 21).trans (((w122.other 21 (by decide)).trans (k21_s118)))),
      ((w126 31).trans (((w122.other 31 (by decide)).trans (k31_s118)))),
      ((w126 20).trans (((w122.other 20 (by decide)).trans (k20_s118)))),
      ((w126 12).trans (((w122.other 12 (by decide)).trans (k12_s118)))),
      ((w126 13).trans (((w122.other 13 (by decide)).trans (k13_s118)))),
      ((w126 14).trans (((w122.other 14 (by decide)).trans (k14_s118)))),
      ((w126 15).trans (((w122.other 15 (by decide)).trans (k15_s118))))⟩,?_,by unfold bytes;rw [b126]⟩
    constructor
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte];exact (((((((((l94.join l98).join l100).join l104).join l106).join l110).join l114).join l118).join l122).join l126)
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed r0w
        | with_reducible exact readAllowed r1w
        | with_reducible exact readAllowed r2w
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte,List.length_cons,List.length_nil]
    · intro x _;unfold bytes;rw [b126]
  rw [ite_eq_right stop3] at h126
  have prior3 := Nat.le_of_not_gt stop3
  have k9_s126 := ((w126 9).trans (((w122.other 9 (by decide)).trans (k9_s118))))
  have k19_s126 := ((w126 19).trans (((w122.other 19 (by decide)).trans (k19_s118))))
  have k18_s126 := ((w126 18).trans (((w122.other 18 (by decide)).trans (k18_s118))))
  have k21_s126 := ((w126 21).trans (((w122.other 21 (by decide)).trans (k21_s118))))
  have k31_s126 := ((w126 31).trans (((w122.other 31 (by decide)).trans (k31_s118))))
  have k20_s126 := ((w126 20).trans (((w122.other 20 (by decide)).trans (k20_s118))))
  have k12_s126 := ((w126 12).trans (((w122.other 12 (by decide)).trans (k12_s118))))
  have k13_s126 := ((w126 13).trans (((w122.other 13 (by decide)).trans (k13_s118))))
  have k14_s126 := ((w126 14).trans (((w122.other 14 (by decide)).trans (k14_s118))))
  have k15_s126 := ((w126 15).trans (((w122.other 15 (by decide)).trans (k15_s118))))
  have k5_s126 := ((w126 5).trans (((w122.other 5 (by decide)).trans (k5_s118))))
  have r3w : Read a (row a i+24) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have z3w : u64At (bytes s) (row a i+24) = u64At m (row a i+24) :=
    mem.node he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  unfold bytes at z3w
  obtain ⟨s130,h130,l130,w130⟩ := op130 ha h126 r3w (by rw [k5_s126];exact addAddr _ 24)
  have g130v : s130.cpu.reg 6 = addr (u64At m (row a i+24)) := by
    rw [w130.value,b126,z3w]
  have b130 : s130.cpu.mem = s.cpu.mem := ((w130.mem).trans (b126))
  obtain ⟨s134,h134,l134,w134,m134⟩ := op134 ha h130 (matched m a i < 4) (by
    rw [g130v,((w130.other 15 (by decide)).trans (k15_s126))];exact limb1_3 prior3)
  have b134 : s134.cpu.mem = s.cpu.mem := ((m134).trans (b130))
  by_cases stop4 : matched m a i < 4
  · rw [ite_eq_left stop4] at h134
    have miss : root m a i ≠ finalized m a := mt matches_root.mpr (by omega)
    simp only [ite_eq_right miss]
    have first : matched m a i = 3 := by omega
    refine ⟨s134,⟨h134,
      ((w134 9).trans (((w130.other 9 (by decide)).trans (k9_s126)))),
      ((w134 19).trans (((w130.other 19 (by decide)).trans (k19_s126)))),
      ((w134 18).trans (((w130.other 18 (by decide)).trans (k18_s126)))),
      ((w134 21).trans (((w130.other 21 (by decide)).trans (k21_s126)))),
      ((w134 31).trans (((w130.other 31 (by decide)).trans (k31_s126)))),
      ((w134 20).trans (((w130.other 20 (by decide)).trans (k20_s126)))),
      ((w134 12).trans (((w130.other 12 (by decide)).trans (k12_s126)))),
      ((w134 13).trans (((w130.other 13 (by decide)).trans (k13_s126)))),
      ((w134 14).trans (((w130.other 14 (by decide)).trans (k14_s126)))),
      ((w134 15).trans (((w130.other 15 (by decide)).trans (k15_s126))))⟩,?_,by unfold bytes;rw [b134]⟩
    constructor
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte];exact (((((((((((l94.join l98).join l100).join l104).join l106).join l110).join l114).join l118).join l122).join l126).join l130).join l134)
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed r0w
        | with_reducible exact readAllowed r1w
        | with_reducible exact readAllowed r2w
        | with_reducible exact readAllowed r3w
    · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,first,↓reduceIte,List.length_cons,List.length_nil]
    · intro x _;unfold bytes;rw [b134]
  rw [ite_eq_right stop4] at h134
  have prior4 := Nat.le_of_not_gt stop4
  have found : matched m a i = 4 := Nat.le_antisymm (matched_le _ _ _) prior4
  simp only [ite_eq_left (matches_root.mp found)]
  refine ⟨s134,⟨h134,
    ((w134 9).trans (((w130.other 9 (by decide)).trans (k9_s126)))),
    ((w134 19).trans (((w130.other 19 (by decide)).trans (k19_s126)))),
    ((w134 18).trans (((w130.other 18 (by decide)).trans (k18_s126)))),
    ((w134 21).trans (((w130.other 21 (by decide)).trans (k21_s126)))),
    ((w134 31).trans (((w130.other 31 (by decide)).trans (k31_s126)))),
    ((w134 20).trans (((w130.other 20 (by decide)).trans (k20_s126))))⟩,?_,by unfold bytes;rw [b134]⟩
  constructor
  · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,found,↓reduceIte];exact (((((((((((l94.join l98).join l100).join l104).join l106).join l110).join l114).join l118).join l122).join l126).join l130).join l134)
  · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,found,↓reduceIte]
    apply localSafe
    all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact readAllowed r0w
      | with_reducible exact readAllowed r1w
      | with_reducible exact readAllowed r2w
      | with_reducible exact readAllowed r3w
  · simp (config := {decide := true}) only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,found,↓reduceIte,List.length_cons,List.length_nil]
  · intro x _;unfold bytes;rw [b134]

end Lantern.Proofs.RISCV64.StorePrune
