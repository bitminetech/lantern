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
def delayLog (e : Env) (_a : Args) : Log := [
    entry e 70 i70,
    entry e 77 i77,
    entry e 81 i81,
    entry e 84 i84]

def delayData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runDelay (ha : admitted e m a) (_he : Entry m a)
    (lt : a.finalized.toNat < current a)
    (h : Ready e a s 70)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (a.validators))
    (gr8 : s.regs.get .r8 = addr (current a))
    (grdx : s.regs.get .rdx = addr (0))
    (grax : s.regs.get .rax = addr (a.finalized.toNat)) :
    ∃ t, Ready e a t (if a.finalized.toNat+5 < current a then 90 else 86) ∧
      Segment e s t (delayLog e a) (delayData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.config+192) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (a.validators) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .rdx = addr (0) := by
  let s70 := s
  have h70 : Ready e a s70 70 := h
  have b70 : s70.mem.read = s.mem.read := rfl
  generalize st70 : step i70 s70 = s77
  obtain ⟨pc70,l70,df70,m70,d70,r70⟩ := exec70 h70.live st70.symm
  have p70 := single ha h70 i70 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st70.symm (xs:=[]) rfl
  have h77 : Ready e a s77 77 := h70.move pc70 l70 df70 m70 .rsi (by simp [sysvCalleeSaved])
    r70 (by rw [r70 _ (by decide)];exact h70.slot)
  have x70 : s77.regs.get .rsi = addr (a.config+192) := by rw [d70,grsi];exact (BitVec.ofNat_add (a.config) 192).symm
  have b77 : s77.mem.read = s.mem.read := by rw [m70]
  generalize st77 : step i77 s77 = s81
  obtain ⟨pc77,l77,df77,m77,d77,r77⟩ := exec77 h77.live st77.symm
  have p77 := single ha h77 i77 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st77.symm (xs:=[]) rfl
  have h81 : Ready e a s81 81 := h77.move pc77 l77 df77 m77 .rax (by simp [sysvCalleeSaved])
    r77 (by rw [r77 _ (by decide)];exact h77.slot)
  have x77 : s81.regs.get .rax = addr (a.finalized.toNat+5) := by rw [d77,r70 .rax (by decide),grax];exact (BitVec.ofNat_add (a.finalized.toNat) 5).symm
  have b81 : s81.mem.read = s.mem.read := by rw [m77];exact b77
  generalize st81 : step i81 s81 = s84
  obtain ⟨pc81,l81,df81,m81,cf81,zf81,r81⟩ := exec81 h81.live st81.symm
  have p81 := single ha h81 i81 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st81.symm (xs:=[]) rfl
  have h84 : Ready e a s84 84 := h81.store pc81 l81 df81 r81 (by unfold Frame;rw [m81];exact h81.frame) rfl
  have b84 : s84.mem.read = s.mem.read := by rw [m81];exact b81
  obtain ⟨s86,h86,p84,m84,r84⟩ := branch84 ha h84 (a.finalized.toNat+5 < current a) (by
      simp only [Cc.eval,cf81,decide_eq_true_eq];erw [x77,r77 .r8 (by decide),r70 .r8 (by decide),gr8,addrVal (finalLt lt),addrVal (currentLt a)])
  have b86 : s86.mem.read = s.mem.read := by rw [m84];exact b84
  exact ⟨_,
    h86,
    (((p70.join p77).join p81).join p84),
    b86,
    (by rw [r84, r81, r77 .rdi (by decide), r70 .rdi (by decide), grdi]),
    (by rw [r84, r81, r77 .rsi (by decide), x70]),
    (by rw [r84, r81, r77 .rcx (by decide), r70 .rcx (by decide), grcx]),
    (by rw [r84, r81, r77 .r11 (by decide), r70 .r11 (by decide), gr11]),
    (by rw [r84, r81, r77 .r8 (by decide), r70 .r8 (by decide), gr8]),
    (by rw [r84, r81, r77 .rdx (by decide), r70 .rdx (by decide), grdx])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
