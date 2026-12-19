import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Safe

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}

theorem finish (ha : admitted e m a) (h : Ready e a.mode i u s) (keep : Held e s)
    (last : i = 616 ∨ i = 624 ∨ i = 632 ∨ i = 640 ∨ i = 648) :
    ∃ f : Final, Walk u s f.sail f.cpu [quiet e i] ∧
      (Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1) ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  have link : s.reg 1 = e.cpu.reg 1 := keep 1 (by simp) (by decide)
  have al : (s.reg 1).toNat % 2 = 0 := by rw [link];exact ha.2.raEven
  have rt : Retired u s return32 := StateCopySize.retireEnd _ _ h.agree h.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have dec : Dec32 a.mode u i return32 := by
    rcases last with rfl|rfl|rfl|rfl|rfl
    · exact decode616 _ _ h.board
    · exact decode624 _ _ h.board
    · exact decode632 _ _ h.board
    · exact decode640 _ _ h.board
    · exact decode648 _ _ h.board
  have step := step32 h.agree h.board h.code i (by omega) (by omega) h.pc _
    (by rcases last with rfl|rfl|rfl|rfl|rfl <;> generalize a.mode = pr <;> cases pr <;> decide) dec ret
  have run : Walk u s fin (effect s return32) [quiet e i] := by
    have obs : quiet e i = event s return32 := (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last step rfl sys ag
  refine ⟨⟨fin,effect s return32⟩,run,⟨⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,link⟩,rfl,rfl⟩
  intro j hj
  change s.reg _ = _
  by_cases hh : j = 2
  · subst j;exact h.sp
  exact keep j (List.mem_cons_of_mem 1 hj) hh

theorem lastAt (last : EndAt) :
    returnAt last = 616 ∨ returnAt last = 624 ∨ returnAt last = 632 ∨ returnAt last = 640 ∨ returnAt last = 648 := by
  cases last <;> decide

def trace (e : Env) (a : Args) (last : EndAt) (path : Tape) :=
  eventsLog e a path ++ [quiet e (returnAt last)]
theorem length (e : Env) {last : EndAt} {path : Tape} (sched : Schedule m a last path) :
    (trace e a last path).length ≤ 16*(90*visits a+9)+1 := by
  have h := sched.bounds.2
  have w := eventBound e a path
  rw [trace,List.length_append]
  change (eventsLog e a path).length + 1 ≤ _
  omega

theorem safe (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule m a last path) : Safe e a (trace e a last path) := by
  refine (safeRoute ha he sched.bounds.1).join ?_
  apply localSafe ha <;> simp [quiet,row,atSP,calls]




end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
