import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}
def bumpLog (e : Env) (_a : Args) : Log := [
    entry e 202 i202,
    entry e 206 i206,
    entry e 210 i210,
    entry e 214 i214]

def bumpData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runBump (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e a s 202)
    (grdi : s.regs.get .rdi = addr (ticket a j))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 183 ∧
      Segment e s t (bumpLog e a) (bumpData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (ticket a (j+1)) ∧
      t.regs.get .rsi = addr (ticket a (idx+1)) ∧
      t.regs.get .rdx = addr (a.count-(idx+1)) ∧
      t.regs.get .rcx = addr (a.out) := by
  let s202 := s
  have h202 : Ready e a s202 202 := h
  have b202 : s202.mem.read = s.mem.read := rfl
  generalize st202 : step i202 s202 = s206
  obtain ⟨pc202,l202,df202,m202,d202,r202⟩ := exec202 h202.live st202.symm
  have p202 := single ha h202 i202 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st202.symm (xs:=[]) rfl
  have h206 : Ready e a s206 206 := h202.move pc202 l202 df202 m202 .rsi (by simp [sysvCalleeSaved])
    r202 (by rw [r202 _ (by decide)];exact h202.slot)
  have x202 : s206.regs.get .rsi = addr (ticket a (idx+1)) := by rw [d202,grsi];exact ticketNext a idx
  have b206 : s206.mem.read = s.mem.read := by rw [m202]
  generalize st206 : step i206 s206 = s210
  obtain ⟨pc206,l206,df206,m206,d206,r206⟩ := exec206 h206.live st206.symm
  have p206 := single ha h206 i206 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st206.symm (xs:=[]) rfl
  have h210 : Ready e a s210 210 := h206.move pc206 l206 df206 m206 .rdi (by simp [sysvCalleeSaved])
    r206 (by rw [r206 _ (by decide)];exact h206.slot)
  have x206 : s210.regs.get .rdi = addr (ticket a (j+1)) := by rw [d206,r202 .rdi (by decide),grdi];exact ticketNext a j
  have b210 : s210.mem.read = s.mem.read := by rw [m206];exact b206
  generalize st210 : step i210 s210 = s214
  obtain ⟨pc210,l210,df210,m210,d210,r210⟩ := exec210 h210.live st210.symm
  have p210 := single ha h210 i210 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st210.symm (xs:=[]) rfl
  have h214 : Ready e a s214 214 := h210.move pc210 l210 df210 m210 .rdx (by simp [sysvCalleeSaved])
    r210 (by rw [r210 _ (by decide)];exact h210.slot)
  have x210 : s214.regs.get .rdx = addr (a.count-(idx+1)) := by rw [d210,r206 .rdx (by decide),r202 .rdx (by decide),grdx,decLeft hi]
  have b214 : s214.mem.read = s.mem.read := by rw [m210];exact b210
  obtain ⟨s216,h216,p214,m214,r214⟩ := back214 ha h214
  have b216 : s216.mem.read = s.mem.read := by rw [m214];exact b214
  exact ⟨_,
    h216,
    (((p202.join p206).join p210).join p214),
    b216,
    (by rw [r214, r210 .rdi (by decide), x206]),
    (by rw [r214, r210 .rsi (by decide), r206 .rsi (by decide), x202]),
    (by rw [r214, x210]),
    (by rw [r214, r210 .rcx (by decide), r206 .rcx (by decide), r202 .rcx (by decide), grcx])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
