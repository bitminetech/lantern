import LanternProofs.PayloadIndexSchedule
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Child

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

noncomputable section

def suffix (e : Env) (a : Args) : EndAt → Log
  | .sort => entry e 248 i248 :: sortTrace e a
  | l => retLog e (returnAt l)

def extra (e : Env) (a : Args) : EndAt → List DataAccess
  | .sort => sortAccess e a
  | _ => retAcc e

def trace (e : Env) (a : Args) (last : EndAt) (path : Tape) :=
  eventsLog e a path ++ suffix e a last

theorem length (e : Env) {last : EndAt} {path : Tape} (sched : Schedule a last path) :
    (trace e a last path).length ≤ 16*1600+1+SortU64.budget (sortArgs a) := by
  have h := sched.bounds.2
  have w := eventBound e a path
  have childLen : (sortTrace e a).length ≤ SortU64.budget (sortArgs a) := by
    rw [sortTrace,Lantern.X86_64.SortU64.trace,List.length_map]
    exact (SortU64.scheduleOk (sortArgs a) .amd).1
  rw [trace,List.length_append]
  cases last <;> simp only [suffix,retLog,List.length_cons,List.length_nil] <;> omega

theorem runSort (ha : admitted e m a) (he : Entry m a) (h : Ready e a t 248)
    (ready : Exit m a t .sort) :
    ∃ f, Run e.fetch t (suffix e a .sort) f ∧ closes 0 (suffix e a .sort) = true ∧ Returned e f ∧
      Result m a (f.regs.get .rax).toNat f.mem.read ∧ Unchanged m a f.mem.read ∧
      SafeLog e a (obs t (suffix e a .sort)) ∧
      accessList (obs t (suffix e a .sort)) = extra e a .sort ∧
      calls e (obs t (suffix e a .sort)) = [] := by
  obtain ⟨en,hit,pre,ptr,num⟩ := ready
  obtain ⟨b,jump,pc,live,df,same,regs⟩ := transfer ha h
  obtain ⟨adm,top,ret⟩ := startSort ha he en hit h pre ptr num pc live df same regs
  obtain ⟨f,run,cl,st,⟨rt,_⟩,kept,ds,cs,low⟩ :=
    Lantern.X86_64.SortU64.execution (child e b) t.mem.read (sortArgs a) (fullEntry he en pre) adm
  have done : Returned e f := by
    refine ⟨rt.1.trans ret,rt.2.1.trans (congrArg (· + 8) top),?_,rt.2.2.2⟩
    intro r hr
    exact (rt.2.2.1 r hr).trans ((congrArg (fun g : Regs => g.get r) regs).trans (h.kept r hr))
  obtain ⟨fr,res⟩ := Lantern.Proofs.GetIndexedPayloadAttestation.finish he en hit pre
    (n:=(f.regs.get .rax).toNat) (c:=f.mem.read) ⟨st,kept.data⟩ kept.frame
  have acc : accessList (obs b (sortTrace e a)) = sortAccess e a := by
    refine ds.trans ?_
    simp only [sortAccess,Lantern.X86_64.SortU64.accesses,Lantern.X86_64.SortU64.dataLog,child,top]
  have silent : calls e (obs b (sortTrace e a)) = [] := cs
  have good : SafeLog e a (obs b (sortTrace e a)) := by
    apply localSafeLog _ acc (safeChild ha he en hit)
    · rw [silent];simp
    · intro x hx
      have sp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := (low x hx).trans top
      unfold shallow;rw [sp,BitVec.add_comm,BitVec.add_sub_cancel];decide
  have seen : obs t (suffix e a .sort) = obs t [entry e 248 i248] ++ obs b (sortTrace e a) :=
    jump.observed (sortTrace e a)
  refine ⟨f,jump.run.append (embed ha run),jump.close cl,done,res,fr,?_,?_,?_⟩
  · rw [seen]
    exact (jump.good (a:=a) (by intro x hx;cases hx)).join good
  · rw [seen,accessList,List.flatMap_append]
    change accessList (obs t [entry e 248 i248]) ++ accessList (obs b (sortTrace e a)) = sortAccess e a
    rw [jump.accesses,acc,List.nil_append]
  · rw [seen,calls_append,jump.silent,silent];rfl

end

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
