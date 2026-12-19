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
def divideLog (e : Env) (_a : Args) : Log := [
    entry e 199 i199,
    entry e 202 i202]

def divideData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runDivide (ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e a s 199)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (grax : s.regs.get .rax = addr (scaled a acc))
    (gr8 : s.regs.get .r8 = addr (10))
    (grdx : s.regs.get .rdx = addr (0)) :
    ∃ t, Ready e a t 205 ∧
      Segment e s t (divideLog e a) (divideData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (entryAt a a.count) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .r8 = addr (scaled a acc / 10) := by
  let s199 := s
  have h199 : Ready e a s199 199 := h
  have b199 : s199.mem.read = s.mem.read := rfl

  have step199 := step_div_r8 s199 h199.live grdx (by rw [gr8];decide)
  dsimp only at step199
  generalize st199 : step i199 s199 = s202 at step199
  obtain ⟨l199,m199,pc199,df199,d199,r199⟩ := step199
  have p199 := single ha h199 i199 rfl (by decide) (by decide) st199.symm (xs:=[]) rfl
  have h202 : Ready e a s202 202 := by
    refine ⟨?_,l199,(r199 .rsp (by decide) (by decide)).trans h199.slot,?_,df199.trans h199.df,?_⟩
    · rw [pc199,h199.pc,BitVec.add_assoc];rfl
    · intro g hg
      exact (r199 g (by intro e;subst g;contradiction) (by intro e;subst g;contradiction)).trans (h199.kept _ hg)
    · unfold Frame;rw [m199];exact h199.frame
  have x199 : s202.regs.get .rax = addr (scaled a acc / 10) := by
    rw [d199,grax,gr8,addrVal (scaledLt a small),addrVal (show 10 < 2^64 by decide)]
  have b202 : s202.mem.read = s.mem.read := by rw [m199]
  generalize st202 : step i202 s202 = s205
  obtain ⟨pc202,l202,df202,m202,d202,r202⟩ := exec202 h202.live st202.symm
  have p202 := single ha h202 i202 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st202.symm (xs:=[]) rfl
  have h205 : Ready e a s205 205 := h202.move pc202 l202 df202 m202 .r8 (by simp [sysvCalleeSaved])
    r202 (by rw [r202 _ (by decide)];exact h202.slot)
  have x202 : s205.regs.get .r8 = addr (scaled a acc / 10) := by rw [d202,x199]
  have b205 : s205.mem.read = s.mem.read := by rw [m202];exact b202
  exact ⟨_,
    h205,
    (p199.join p202),
    b205,
    (by rw [r202 .rdi (by decide), r199 .rdi (by decide) (by decide), grdi]),
    (by rw [r202 .rcx (by decide), r199 .rcx (by decide) (by decide), grcx]),
    (by rw [r202 .r9 (by decide), r199 .r9 (by decide) (by decide), gr9]),
    (by rw [r202 .r10 (by decide), r199 .r10 (by decide) (by decide), gr10]),
    x202⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
