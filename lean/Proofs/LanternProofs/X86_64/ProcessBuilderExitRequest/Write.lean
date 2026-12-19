import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.X86_64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def writeLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 225 i225]

def writeData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (record a idx+88) 8]


theorem runWrite (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.write idx))
    (_orig : s.mem.read = m)
    (h : Ready e a s 225)
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (grax : s.regs.get .rax = addr (deadline a)) :
    ∃ t, Ready e a t 229 ∧
      Segment e s t (writeLog e a idx) (writeData e a idx) ∧
      Wrote s.mem.read t.mem.read (record a idx+88) 8 (deadline a) ∧
      t.regs.get .r8 = addr (a.out) := by
  let s225 := s
  have h225 : Ready e a s225 225 := h
  have b225 : s225.mem.read = s.mem.read := rfl
  obtain ⟨hi,small⟩ := hp
  unfold cap at small
  generalize st225 : step i225 s225 = s229
  obtain ⟨pc225,l225,df225,m225,r225⟩ := exec225 h225.live st225.symm
  have loc225 : s225.regs.get .r9 + 88 = addr (record a idx+88) := by rw [gr9];exact plusAddr _ 88 _ rfl
  erw [loc225] at m225
  have p225 := single ha h225 i225 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st225.symm
    (xs:=[wr (record a idx+88) 8]) (by simp [accessOf,dataAccesses,operandAccess,i225,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc225)
  obtain ⟨fr225,data225,same225⟩ := publish (t:=s229) h225.frame (exitSpan he hi).fit
    (exitSpan he hi).wr (n:=deadline a) small (by rw [m225,grax])
  have wr225 : Wrote s225.mem.read s229.mem.read (record a idx+88) 8 (deadline a) := ⟨data225.2,same225⟩
  have h229 : Ready e a s229 229 := h225.store pc225 l225 df225 r225 fr225 rfl
  rw [b225] at wr225
  have b229 := wr225
  exact ⟨_,
    h229,
    p225,
    b229,
    (by rw [r225, gr8])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
