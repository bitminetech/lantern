import LanternProofs.RISCV64.StorePrune.MarkOps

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


theorem runSkip {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (start : (backend e m a).copying f i s)
    (inv : Rows m (bytes s) a f i) (dead : keep m a f i = false) :
    ∃ t, (backend e m a).copying f (i+1) t ∧ Block e a s t [.skip i] 469 ∧ bytes t = bytes s := by
  obtain ⟨h,g9,g19,g18,g21,g31,g20,g22,g23⟩ := start
  obtain ⟨s212,h212,l212,w212,m212⟩ := op212 ha h (False) (by
    rw [g19,g22,asNat (blocksFit he),asNat (Nat.lt_trans hi (blocksFit he))];exact iff_false_intro (Nat.not_le.mpr hi))
  have b212 : s212.cpu.mem = s.cpu.mem := m212
  rw [ite_false] at h212
  have read := (cellWrite he ok hi).toRead
  have val := inv.entries i hi
  simp only [remap,ite_eq_left hi,dead,Bool.false_eq_true,ite_false] at val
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
  have g222v : s222.cpu.reg 5 = addr (missing) := by
    rw [w222.value,b220,val]
  have b222 : s222.cpu.mem = s.cpu.mem := ((w222.mem).trans (b220))
  obtain ⟨s226,h226,l226,w226⟩ := op226 ha h222
  have b226 : s226.cpu.mem = s.cpu.mem := ((w226.mem).trans (b222))
  obtain ⟨s228,h228,l228,w228,m228⟩ := op228 ha h226 (True) (by
    rw [((w226.other 5 (by decide)).trans (g222v)),w226.value];exact iff_true_intro rfl)
  have b228 : s228.cpu.mem = s.cpu.mem := ((m228).trans (b226))
  rw [ite_true] at h228
  obtain ⟨s316,h316,l316,w316⟩ := op316 ha h228
  have g316v : s316.cpu.reg 22 = addr (i+1) := by
    rw [w316.value,((w228 22).trans (((w226.other 22 (by decide)).trans (((w222.other 22 (by decide)).trans (((w220.other 22 (by decide)).trans (((w216.other 22 (by decide)).trans (((w212 22).trans (g22)))))))))))),incAddr]
  have b316 : s316.cpu.mem = s.cpu.mem := ((w316.mem).trans (b228))
  obtain ⟨s318,h318,l318,w318,m318⟩ := op318 ha h316
  have b318 : s318.cpu.mem = s.cpu.mem := ((m318).trans (b316))
  refine ⟨s318,⟨h318,
    ((w318 9).trans (((w316.other 9 (by decide)).trans (((w228 9).trans (((w226.other 9 (by decide)).trans (((w222.other 9 (by decide)).trans (((w220.other 9 (by decide)).trans (((w216.other 9 (by decide)).trans (((w212 9).trans (g9)))))))))))))))),
    ((w318 19).trans (((w316.other 19 (by decide)).trans (((w228 19).trans (((w226.other 19 (by decide)).trans (((w222.other 19 (by decide)).trans (((w220.other 19 (by decide)).trans (((w216.other 19 (by decide)).trans (((w212 19).trans (g19)))))))))))))))),
    ((w318 18).trans (((w316.other 18 (by decide)).trans (((w228 18).trans (((w226.other 18 (by decide)).trans (((w222.other 18 (by decide)).trans (((w220.other 18 (by decide)).trans (((w216.other 18 (by decide)).trans (((w212 18).trans (g18)))))))))))))))),
    ((w318 21).trans (((w316.other 21 (by decide)).trans (((w228 21).trans (((w226.other 21 (by decide)).trans (((w222.other 21 (by decide)).trans (((w220.other 21 (by decide)).trans (((w216.other 21 (by decide)).trans (((w212 21).trans (g21)))))))))))))))),
    ((w318 31).trans (((w316.other 31 (by decide)).trans (((w228 31).trans (((w226.other 31 (by decide)).trans (((w222.other 31 (by decide)).trans (((w220.other 31 (by decide)).trans (((w216.other 31 (by decide)).trans (((w212 31).trans (g31)))))))))))))))),
    ((w318 20).trans (((w316.other 20 (by decide)).trans (((w228 20).trans (((w226.other 20 (by decide)).trans (((w222.other 20 (by decide)).trans (((w220.other 20 (by decide)).trans (((w216.other 20 (by decide)).trans (((w212 20).trans (g20)))))))))))))))),
    ((w318 22).trans (g316v)),
    ((w318 23).trans (((w316.other 23 (by decide)).trans (((w228 23).trans (((w226.other 23 (by decide)).trans (((w222.other 23 (by decide)).trans (((w220.other 23 (by decide)).trans (((w216.other 23 (by decide)).trans (((w212 23).trans (g23))))))))))))))))⟩,?_,by unfold bytes;rw [b318]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (((((((l212.join l216).join l220).join l222).join l226).join l228).join l316).join l318)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact readAllowed read
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b318]

end Lantern.Proofs.RISCV64.StorePrune
