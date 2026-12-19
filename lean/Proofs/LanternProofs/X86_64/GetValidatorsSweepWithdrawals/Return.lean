import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Safe

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def retAcc (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
def retLog (e : Env) (i : Nat) : Log := [entry e i i484]

theorem returnByte (ha : admitted e m a) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  rw [stack,stackLow,ha.2.2]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8 - 8)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64)]
  exact hj

theorem finish (ha : admitted e m a) (g : Ready e a t i) (last : i = 484 ∨ i = 490 ∨ i = 496 ∨ i = 502 ∨ i = 508) :
    ∃ f, Run e.fetch t (retLog e i) f ∧ closes 0 (retLog e i) = true ∧ Returned e f ∧
      f.mem = t.mem ∧ f.regs.get .rax = t.regs.get .rax ∧
      accessList (obs t (retLog e i)) = retAcc e ∧ calls e (obs t (retLog e i)) = [] ∧
      ∀ x ∈ obs t (retLog e i), shallow e x.1 := by
  have top : t.regs.get .rsp = e.cpu.regs.get .rsp := g.slot
  have same : t.mem.readSize .q (t.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [top]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    have small : j < 8 := hj
    exact g.frame _ (ha.2.1.stackApart _ (returnByte ha j small)).2.2
  have can : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true := by rw [same];exact ha.2.1.returnCanonical
  let f := step i484 t
  have last : Run e.fetch t [entry e i i484] f := by
    unfold entry
    rw [← g.pc]
    exact .step g.live (getOp ha (g.loaded ha) g.pc (by rcases last with rfl|rfl|rfl|rfl|rfl <;> rfl) (by rcases last with rfl|rfl|rfl|rfl|rfl <;> decide)) (.nil _)
  obtain ⟨live,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.BalanceChurn.step_ret_q t g.live can

  have ret : Returned e f := by
    refine ⟨pcf.trans same,spf.trans (congrArg (· + 8) top),?_,dff.trans g.df⟩
    intro r hr
    exact (gf r (by intro eq;subst r;simp [sysvCalleeSaved] at hr)).trans (g.kept r hr)
  refine ⟨f,last,rfl,ret,mf,gf .rax (by decide),?_,rfl,?_⟩
  · rw [retAcc,← top];rfl
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact g.shallow ha

theorem lastAt (last : EndAt) :
    returnAt last = 484 ∨ returnAt last = 490 ∨ returnAt last = 496 ∨ returnAt last = 502 ∨ returnAt last = 508 := by
  cases last <;> decide

def trace (e : Env) (a : Args) (last : EndAt) (path : Tape) :=
  eventsLog e a path ++ retLog e (returnAt last)
theorem length (e : Env) {last : EndAt} {path : Tape} (sched : Schedule m a last path) :
    (trace e a last path).length ≤ 16*(90*visits a+9)+1 := by
  have h := sched.bounds.2
  have w := eventBound e a path
  rw [trace,List.length_append]
  change (eventsLog e a path).length + 1 ≤ _
  omega


end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
