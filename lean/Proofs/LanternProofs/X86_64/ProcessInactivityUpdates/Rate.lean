import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def rateLog (e : Env) (_a : Args) : Log := [
    entry e 86 i86]

def rateData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.config+200) 8]


theorem runRate (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read 0)
    (h : Ready e a s 86)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.config+192))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (a.validators))
    (gr8 : s.regs.get .r8 = addr (current a))
    (_grdx : s.regs.get .rdx = addr (0)) :
    ∃ t, Ready e a t 90 ∧
      Segment e s t (rateLog e a) (rateData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.config+192) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (a.validators) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .rdx = addr (a.rate.toNat) := by
  let s86 := s
  have h86 : Ready e a s86 86 := h
  have b86 : s86.mem.read = s.mem.read := rfl
  generalize st86 : step i86 s86 = s90
  obtain ⟨pc86,l86,df86,m86,d86,r86⟩ := exec86 h86.live st86.symm
  have loc86 : s86.regs.get .rsi + 8 = addr (a.config+200) := by rw [grsi];exact (BitVec.ofNat_add (a.config+192) 8).symm
  erw [loc86] at d86
  have p86 := single ha h86 i86 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st86.symm
    (xs:=[rd (a.config+200) 8]) (by simp [accessOf,dataAccesses,operandAccess,i86,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc86)
  have h90 : Ready e a s90 90 := h86.move pc86 l86 df86 m86 .rdx (by simp [sysvCalleeSaved])
    r86 (by rw [r86 _ (by decide)];exact h86.slot)
  have x86 : s90.regs.get .rdx = addr (a.rate.toNat) := by exact d86.trans (readWord (s:=s86) (configSpan he (off:=200) (by decide)).fit (show u64At s86.mem.read (a.config+200) = a.rate.toNat from by rw [b86];exact (read.read (Nat.zero_le _) (configSpan he (off:=200) (by decide)).toInput).trans he.rate))
  have b90 : s90.mem.read = s.mem.read := by rw [m86]
  exact ⟨_,
    h90,
    p86,
    b90,
    (by rw [r86 .rdi (by decide), grdi]),
    (by rw [r86 .rsi (by decide), grsi]),
    (by rw [r86 .rcx (by decide), grcx]),
    (by rw [r86 .r11 (by decide), gr11]),
    (by rw [r86 .r8 (by decide), gr8]),
    x86⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
