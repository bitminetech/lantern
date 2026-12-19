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
def testLog (e : Env) (_a : Args) : Log := [
    entry e 112 i112,
    entry e 115 i115]

def testData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runTest (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 112)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if a.validators - idx = 0 then 161 else 117) ∧
      Segment e s t (testLog e a) (testData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (entryAt a a.count) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (acc) := by
  let s112 := s
  have h112 : Ready e a s112 112 := h
  have b112 : s112.mem.read = s.mem.read := rfl
  generalize st112 : step i112 s112 = s115
  obtain ⟨pc112,l112,df112,m112,zf112,r112⟩ := exec112 h112.live st112.symm
  have p112 := single ha h112 i112 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st112.symm (xs:=[]) rfl
  have h115 : Ready e a s115 115 := h112.store pc112 l112 df112 r112 (by unfold Frame;rw [m112];exact h112.frame) rfl
  have b115 : s115.mem.read = s.mem.read := by rw [m112]
  obtain ⟨s117,h117,p115,m115,r115⟩ := branch115 ha h115 (a.validators - idx = 0) (by
      simp only [Cc.eval,zf112];rw [gr8];rw [beq_iff_eq];exact addrZero (leftLt he idx))
  have b117 : s117.mem.read = s.mem.read := by rw [m115];exact b115
  exact ⟨_,
    h117,
    (p112.join p115),
    b117,
    (by rw [r115, r112, grdi]),
    (by rw [r115, r112, grcx]),
    (by rw [r115, r112, gr9]),
    (by rw [r115, r112, gr10]),
    (by rw [r115, r112, gr8]),
    (by rw [r115, r112, grsi]),
    (by rw [r115, r112, grdx]),
    (by rw [r115, r112, gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
