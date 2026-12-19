import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.X86_64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def clipLog (e : Env) (_a : Args) : Log := [
    entry e 400 i400]

def clipData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runClip (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 400)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a))
    (grdx : s.regs.get .rdx = addr (bal xs idx)) :
    ∃ t, Ready e a t 403 ∧
      Segment e s t (clipLog e a) (clipData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) ∧
      t.regs.get .rdx = addr (bal xs idx) ∧
      t.regs.get .rax = addr (bal xs idx) := by
  let s400 := s
  have h400 : Ready e a s400 400 := h
  have b400 : s400.mem.read = s.mem.read := rfl
  generalize st400 : step i400 s400 = s403
  obtain ⟨pc400,l400,df400,m400,d400,r400⟩ := exec400 h400.live st400.symm
  have p400 := single ha h400 i400 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st400.symm (xs:=[]) rfl
  have h403 : Ready e a s403 403 := h400.move pc400 l400 df400 m400 .rax (by simp [sysvCalleeSaved])
    r400 (by rw [r400 _ (by decide)];exact h400.slot)
  have x400 : s403.regs.get .rax = addr (bal xs idx) := by rw [d400,grdx]
  have b403 : s403.mem.read = s.mem.read := by rw [m400]
  exact ⟨_,
    h403,
    p400,
    b403,
    (by rw [r400 .rcx (by decide), grcx]),
    (by rw [r400 .rsi (by decide), grsi]),
    (by rw [r400 .r8 (by decide), gr8]),
    (by rw [r400 .rdi (by decide), grdi]),
    (by rw [r400 .r9 (by decide), gr9]),
    (by rw [r400 .r10 (by decide), gr10]),
    (by rw [r400 .r11 (by decide), gr11]),
    (by rw [r400 .rdx (by decide), grdx]),
    x400⟩

end Lantern.Proofs.X86_64.ProcessSlashings
