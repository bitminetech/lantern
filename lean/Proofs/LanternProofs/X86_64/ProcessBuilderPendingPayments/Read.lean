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
def readLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 309 i309]

def readData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (pay a (7*slots a + idx)) 8]


theorem runRead (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (pay a (7*slots a + idx)) = (a.words (7*slots a + idx)).toNat)
    (_hi : idx < 7*slots a)
    (h : Ready e a s 309)
    (grdi : s.regs.get .rdi = addr (pay a idx))
    (grsi : s.regs.get .rsi = addr (pay a (7*slots a + idx)))
    (grdx : s.regs.get .rdx = addr (7*slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (0)) :
    ∃ t, Ready e a t 312 ∧
      Segment e s t (readLog e a idx) (readData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (pay a idx) ∧
      t.regs.get .rsi = addr (pay a (7*slots a + idx)) ∧
      t.regs.get .rdx = addr (7*slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (0) ∧
      t.regs.get .rax = addr ((a.words (7*slots a + idx)).toNat) := by
  let s309 := s
  have h309 : Ready e a s309 309 := h
  have b309 : s309.mem.read = s.mem.read := rfl
  generalize st309 : step i309 s309 = s312
  obtain ⟨pc309,l309,df309,m309,d309,r309⟩ := exec309 h309.live st309.symm
  have loc309 : s309.regs.get .rsi = addr (pay a (7*slots a + idx)) := by rw [grsi]
  erw [loc309] at d309
  have p309 := single ha h309 i309 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st309.symm
    (xs:=[rd (pay a (7*slots a + idx)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i309,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc309)
  have h312 : Ready e a s312 312 := h309.move pc309 l309 df309 m309 .rax (by simp [sysvCalleeSaved])
    r309 (by rw [r309 _ (by decide)];exact h309.slot)
  have x309 : s312.regs.get .rax = addr ((a.words (7*slots a + idx)).toNat) := by exact d309.trans (readWord (s:=s309) (paySpan he (i:=(7*slots a + idx)) (by omega)).fit (show u64At s309.mem.read (pay a (7*slots a + idx)) = (a.words (7*slots a + idx)).toNat from by rw [b309];exact load))
  have b312 : s312.mem.read = s.mem.read := by rw [m309]
  exact ⟨_,
    h312,
    p309,
    b312,
    (by rw [r309 .rdi (by decide), grdi]),
    (by rw [r309 .rsi (by decide), grsi]),
    (by rw [r309 .rdx (by decide), grdx]),
    (by rw [r309 .rcx (by decide), grcx]),
    (by rw [r309 .r8 (by decide), gr8]),
    x309⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
