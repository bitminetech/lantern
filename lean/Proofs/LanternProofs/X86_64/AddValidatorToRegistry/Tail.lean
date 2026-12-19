import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Transfer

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

def endLog (e : Env) (m : Memory) (a : Args) :=
  lantern_get_validator_from_deposit.trace (enter e e.cpu a) m a.deposit
def endAccess (e : Env) (m : Memory) (a : Args) :=
  lantern_get_validator_from_deposit.accesses (enter e e.cpu a) m a.deposit

theorem constructorRun (he : Entry m a) (ha : admitted e m a)
    (h : Ready e a s 313) (bank : Bank m a 9 s.mem.read)
    (key : s.regs.get .rdi = addr a.key) (cred : s.regs.get .rsi = addr a.credentials)
    (amt : s.regs.get .rdx = addr a.amount) (dst : s.regs.get .rcx = addr (vhEnd a)) :
    ∃ f, Run e.fetch s (endLog e m a) f ∧ closes 0 (endLog e m a) = true ∧
      Returned e f ∧ (f.regs.get .rax).toNat = 0 ∧ Success m a f.mem.read ∧
      accessList (obs s (endLog e m a)) = endAccess e m a ∧
      calls e (obs s (endLog e m a)) = [] ∧ ∀ x ∈ obs s (endLog e m a), shallow e x.1 := by
  have ok := enterOK he ha h bank key cred amt dst
  obtain ⟨f,w,cl,post,⟨⟨ret,_⟩,_⟩,acc,silent,sp⟩ := lantern_get_validator_from_deposit.execution _ _ _ (constructorEntry he bank.ok _) ok
  have top : s.regs.get .rsp = e.cpu.regs.get .rsp := h.slot
  obtain ⟨status,res⟩ := bank.finish he _ post
  refine ⟨f,moveRun ha w,cl,?_,status,res,?_,silent,?_⟩
  · obtain ⟨pc,rsp,save,df⟩ := ret
    exact ⟨pc.trans (stackWord ha h),rsp.trans (congrArg (·+8) top),
      fun g hg => (save g hg).trans (h.kept g hg),df⟩
  · refine acc.trans ?_
    simp only [lantern_get_validator_from_deposit.accesses,endAccess,enter,top]
  · intro x hx
    have z : x.1.regs.get .rsp = s.regs.get .rsp := sp x hx
    unfold shallow
    rw [z,top,BitVec.add_comm,BitVec.add_sub_cancel];decide

end Lantern.Proofs.X86_64.AddValidatorToRegistry
