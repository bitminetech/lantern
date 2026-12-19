import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def invalidLog (e : Env) (_a : Args) : Log := [
    entry e 341 i341,
    entry e 346 i346,
    entry e 349 i349]

def invalidData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 341)
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 351 ∧
      Segment e s t (invalidLog e a) (invalidData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (4) ∧
      t.regs.get .rax = addr (0) := by
  let s341 := s
  have h341 : Ready e a s341 341 := h
  have b341 : s341.mem.read = s.mem.read := rfl
  generalize st341 : step i341 s341 = s346
  obtain ⟨pc341,l341,df341,m341,d341,r341⟩ := exec341 h341.live st341.symm
  have p341 := single ha h341 i341 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st341.symm (xs:=[]) rfl
  have h346 : Ready e a s346 346 := h341.move pc341 l341 df341 m341 .rax (by simp [sysvCalleeSaved])
    r341 (by rw [r341 _ (by decide)];exact h341.slot)
  have x341 : s346.regs.get .rax = addr (4) := by exact d341
  have b346 : s346.mem.read = s.mem.read := by rw [m341]
  generalize st346 : step i346 s346 = s349
  obtain ⟨pc346,l346,df346,m346,r346⟩ := exec346 h346.live st346.symm
  have loc346 : s346.regs.get .rcx = addr (a.out) := by rw [r341 .rcx (by decide),grcx]
  erw [loc346] at m346
  have p346 := single ha h346 i346 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st346.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i346,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc346)
  obtain ⟨fr346,data346,same346⟩ := publish (t:=s349) h346.frame (outSpan he).fit
    (outSpan he).wr (n:=4) (by decide) (by rw [m346,x341])
  have wr346 : Wrote s346.mem.read s349.mem.read (a.out) 8 (4) := ⟨data346.2,same346⟩
  have h349 : Ready e a s349 349 := h346.store pc346 l346 df346 r346 fr346 rfl
  rw [b346] at wr346
  have b349 := wr346
  generalize st349 : step i349 s349 = s351
  obtain ⟨pc349,l349,df349,m349,d349,r349⟩ := exec349 h349.live st349.symm
  have p349 := single ha h349 i349 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st349.symm (xs:=[]) rfl
  have h351 : Ready e a s351 351 := h349.move pc349 l349 df349 m349 .rax (by simp [sysvCalleeSaved])
    r349 (by rw [r349 _ (by decide)];exact h349.slot)
  have x349 : s351.regs.get .rax = addr (0) := by exact d349
  have b351 : Wrote s.mem.read s351.mem.read (a.out) 8 (4) := by rw [m349];exact b349
  exact ⟨_,
    h351,
    ((p341.join p346).join p349),
    b351,
    x349⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
