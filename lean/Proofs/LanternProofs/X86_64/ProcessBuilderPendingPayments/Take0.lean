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
def take0Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 226 i226]

def take0Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (pay a (7 * idx+1+0)) 8]


theorem runTake0 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (pay a (7 * idx+1+0)) = (a.words (7 * idx+1+0)).toNat)
    (_hi : idx < slots a)
    (h : Ready e a s 226)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k)) :
    ∃ t, Ready e a t 230 ∧
      Segment e s t (take0Log e a idx) (take0Data e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) ∧
      t.regs.get .rax = addr ((a.words (7 * idx+1+0)).toNat) := by
  let s226 := s
  have h226 : Ready e a s226 226 := h
  have b226 : s226.mem.read = s.mem.read := rfl
  generalize st226 : step i226 s226 = s230
  obtain ⟨pc226,l226,df226,m226,d226,r226⟩ := exec226 h226.live st226.symm
  have loc226 : s226.regs.get .rsi + 8 = addr (pay a (7 * idx+1+0)) := by rw [grsi];apply plusAddr (y:=8);unfold pay;omega
  erw [loc226] at d226
  have p226 := single ha h226 i226 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st226.symm
    (xs:=[rd (pay a (7 * idx+1+0)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i226,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc226)
  have h230 : Ready e a s230 230 := h226.move pc226 l226 df226 m226 .rax (by simp [sysvCalleeSaved])
    r226 (by rw [r226 _ (by decide)];exact h226.slot)
  have x226 : s230.regs.get .rax = addr ((a.words (7 * idx+1+0)).toNat) := by exact d226.trans (readWord (s:=s226) (paySpan he (i:=7 * idx+1+0) (by omega)).fit (show u64At s226.mem.read (pay a (7 * idx+1+0)) = (a.words (7 * idx+1+0)).toNat from by rw [b226];exact load))
  have b230 : s230.mem.read = s.mem.read := by rw [m226]
  exact ⟨_,
    h230,
    p226,
    b230,
    (by rw [r226 .rdi (by decide), grdi]),
    (by rw [r226 .rsi (by decide), grsi]),
    (by rw [r226 .rdx (by decide), grdx]),
    (by rw [r226 .rcx (by decide), grcx]),
    (by rw [r226 .r8 (by decide), gr8]),
    (by rw [r226 .r9 (by decide), gr9]),
    (by rw [r226 .r10 (by decide), gr10]),
    x226⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
