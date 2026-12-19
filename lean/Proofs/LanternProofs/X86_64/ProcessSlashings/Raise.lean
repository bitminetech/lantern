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
def raiseLog (e : Env) (_a : Args) : Log := [
    entry e 110 i110]

def raiseData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runRaise (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 110)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (grax : s.regs.get .rax = addr (1000000000)) :
    ∃ t, Ready e a t 113 ∧
      Segment e s t (raiseLog e a) (raiseData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (1000000000) := by
  let s110 := s
  have h110 : Ready e a s110 110 := h
  have b110 : s110.mem.read = s.mem.read := rfl
  generalize st110 : step i110 s110 = s113
  obtain ⟨pc110,l110,df110,m110,d110,r110⟩ := exec110 h110.live st110.symm
  have p110 := single ha h110 i110 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st110.symm (xs:=[]) rfl
  have h113 : Ready e a s113 113 := h110.move pc110 l110 df110 m110 .r11 (by simp [sysvCalleeSaved])
    r110 (by rw [r110 _ (by decide)];exact h110.slot)
  have x110 : s113.regs.get .r11 = addr (1000000000) := by rw [d110,grax]
  have b113 : s113.mem.read = s.mem.read := by rw [m110]
  exact ⟨_,
    h113,
    p110,
    b113,
    (by rw [r110 .rdi (by decide), grdi]),
    (by rw [r110 .rcx (by decide), grcx]),
    x110⟩

end Lantern.Proofs.X86_64.ProcessSlashings
