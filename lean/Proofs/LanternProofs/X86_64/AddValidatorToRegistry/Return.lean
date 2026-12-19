import LanternProofs.X86_64.AddValidatorToRegistry.Tail
import LanternProofs.X86_64.AddValidatorToRegistry.Small
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def retAcc (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
def retLog (e : Env) (i : Nat) : Log := [entry e i i476]

theorem finish (ha : admitted e m a) (g : Ready e a t i) (last : i = 476) :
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
  let f := step i476 t
  have last : Run e.fetch t [entry e i i476] f := by
    unfold entry
    rw [← g.pc]
    exact .step g.live (getOp ha (g.loaded ha) g.pc (by subst i; rfl) (by subst i; decide)) (.nil _)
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


def Complete (e : Env) (m : Memory) (a : Args) (s : Cpu) (l : Log) (xs : List DataAccess) :=
  ∃ f, Run e.fetch s l f ∧ closes 0 l = true ∧ Returned e f ∧
    result m a (f.regs.get .rax).toNat f.mem.read ∧ accessList (obs s l) = xs ∧
    calls e (obs s l) = [] ∧ ∀ x ∈ obs s l, shallow e x.1

theorem prepend {l r : Log} {xs ys : List DataAccess} (p : Segment e s t l xs)
    (q : Complete e m a t r ys) : Complete e m a s (l++r) (xs++ys) := by
  obtain ⟨f,w,cl,o,z,ds,cs,sp⟩ := q
  refine ⟨f,p.run.append w,p.close cl,o,z,?_,?_,?_⟩
  · rw [p.observed,accessList,List.flatMap_append]
    exact congr (congrArg List.append p.accesses) ds
  · rw [p.observed,calls_append,p.silent,cs];rfl
  · rw [p.observed]
    exact fun _ mem => (List.mem_append.mp mem).elim (p.sp _) (sp _)

end Lantern.Proofs.X86_64.AddValidatorToRegistry
