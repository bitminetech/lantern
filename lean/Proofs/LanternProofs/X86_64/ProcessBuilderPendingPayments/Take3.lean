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
def take3Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 249 i249]

def take3Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (pay a (7 * idx+1+3)) 8]


theorem runTake3 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (pay a (7 * idx+1+3)) = (a.words (7 * idx+1+3)).toNat)
    (_hi : idx < slots a)
    (h : Ready e a s 249)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k)) :
    ∃ t, Ready e a t 253 ∧
      Segment e s t (take3Log e a idx) (take3Data e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) ∧
      t.regs.get .rax = addr ((a.words (7 * idx+1+3)).toNat) := by
  let s249 := s
  have h249 : Ready e a s249 249 := h
  have b249 : s249.mem.read = s.mem.read := rfl
  generalize st249 : step i249 s249 = s253
  obtain ⟨pc249,l249,df249,m249,d249,r249⟩ := exec249 h249.live st249.symm
  have loc249 : s249.regs.get .rsi + 32 = addr (pay a (7 * idx+1+3)) := by rw [grsi];apply plusAddr (y:=32);unfold pay;omega
  erw [loc249] at d249
  have p249 := single ha h249 i249 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st249.symm
    (xs:=[rd (pay a (7 * idx+1+3)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i249,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc249)
  have h253 : Ready e a s253 253 := h249.move pc249 l249 df249 m249 .rax (by simp [sysvCalleeSaved])
    r249 (by rw [r249 _ (by decide)];exact h249.slot)
  have x249 : s253.regs.get .rax = addr ((a.words (7 * idx+1+3)).toNat) := by exact d249.trans (readWord (s:=s249) (paySpan he (i:=7 * idx+1+3) (by omega)).fit (show u64At s249.mem.read (pay a (7 * idx+1+3)) = (a.words (7 * idx+1+3)).toNat from by rw [b249];exact load))
  have b253 : s253.mem.read = s.mem.read := by rw [m249]
  exact ⟨_,
    h253,
    p249,
    b253,
    (by rw [r249 .rdi (by decide), grdi]),
    (by rw [r249 .rsi (by decide), grsi]),
    (by rw [r249 .rdx (by decide), grdx]),
    (by rw [r249 .rcx (by decide), grcx]),
    (by rw [r249 .r8 (by decide), gr8]),
    (by rw [r249 .r9 (by decide), gr9]),
    (by rw [r249 .r10 (by decide), gr10]),
    x249⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
