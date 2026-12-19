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
def limitLog (e : Env) (_a : Args) : Log := [
    entry e 216 i216]

def limitData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runLimit (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 216)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a)) :
    ∃ t, Ready e a t 219 ∧
      Segment e s t (limitLog e a) (limitData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (stake a) ∧
      t.regs.get .rax = addr (stake a) := by
  let s216 := s
  have h216 : Ready e a s216 216 := h
  have b216 : s216.mem.read = s.mem.read := rfl
  generalize st216 : step i216 s216 = s219
  obtain ⟨pc216,l216,df216,m216,d216,r216⟩ := exec216 h216.live st216.symm
  have p216 := single ha h216 i216 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st216.symm (xs:=[]) rfl
  have h219 : Ready e a s219 219 := h216.move pc216 l216 df216 m216 .rax (by simp [sysvCalleeSaved])
    r216 (by rw [r216 _ (by decide)];exact h216.slot)
  have x216 : s219.regs.get .rax = addr (stake a) := by rw [d216,gr11]
  have b219 : s219.mem.read = s.mem.read := by rw [m216]
  exact ⟨_,
    h219,
    p216,
    b219,
    (by rw [r216 .rdi (by decide), grdi]),
    (by rw [r216 .rcx (by decide), grcx]),
    (by rw [r216 .r11 (by decide), gr11]),
    x216⟩

end Lantern.Proofs.X86_64.ProcessSlashings
