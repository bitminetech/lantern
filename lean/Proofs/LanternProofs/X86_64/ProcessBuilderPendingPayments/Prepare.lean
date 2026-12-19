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
def prepareLog (e : Env) (a : Args) : Log := [
    entry e 293 (i293 a.preset),
    entry e 298 i298,
    entry e 301 (i301 a.preset),
    entry e 306 i306]

def prepareData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runPrepare (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 293)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (pay a (7*slots a))) :
    ∃ t, Ready e a t 309 ∧
      Segment e s t (prepareLog e a) (prepareData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (pay a 0) ∧
      t.regs.get .rsi = addr (pay a (7*slots a+0)) ∧
      t.regs.get .rdx = addr (7*slots a-0) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (0) := by
  let s293 := s
  have h293 : Ready e a s293 293 := h
  have b293 : s293.mem.read = s.mem.read := rfl
  generalize st293 : step (i293 a.preset) s293 = s298
  obtain ⟨pc293,l293,df293,m293,d293,r293⟩ := exec293 a.preset h293.live st293.symm
  have p293 := single ha h293 (i293 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st293.symm (xs:=[]) rfl
  have h298 : Ready e a s298 298 := h293.move pc293 l293 df293 m293 .rax (by simp [sysvCalleeSaved])
    r293 (by rw [r293 _ (by decide)];exact h293.slot)
  have x293 : s298.regs.get .rax = addr (payOffset a.preset) := by rw [d293];generalize a.preset = pr;cases pr <;> rfl
  have b298 : s298.mem.read = s.mem.read := by rw [m293]
  generalize st298 : step i298 s298 = s301
  obtain ⟨pc298,l298,df298,m298,d298,r298⟩ := exec298 h298.live st298.symm
  have p298 := single ha h298 i298 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st298.symm (xs:=[]) rfl
  have h301 : Ready e a s301 301 := h298.move pc298 l298 df298 m298 .rdi (by simp [sysvCalleeSaved])
    r298 (by rw [r298 _ (by decide)];exact h298.slot)
  have x298 : s301.regs.get .rdi = addr (pay a 0) := by rw [d298,r293 .rdi (by decide),grdi,x293];exact plusAddr (a.state) (payOffset a.preset) (pay a 0) (by unfold pay;omega)
  have b301 : s301.mem.read = s.mem.read := by rw [m298];exact b298
  generalize st301 : step (i301 a.preset) s301 = s306
  obtain ⟨pc301,l301,df301,m301,d301,r301⟩ := exec301 a.preset h301.live st301.symm
  have p301 := single ha h301 (i301 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st301.symm (xs:=[]) rfl
  have h306 : Ready e a s306 306 := h301.move pc301 l301 df301 m301 .rdx (by simp [sysvCalleeSaved])
    r301 (by rw [r301 _ (by decide)];exact h301.slot)
  have x301 : s306.regs.get .rdx = addr (7*slots a) := by rw [d301];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  have b306 : s306.mem.read = s.mem.read := by rw [m301];exact b301
  generalize st306 : step i306 s306 = s309
  obtain ⟨pc306,l306,df306,m306,d306,r306⟩ := exec306 h306.live st306.symm
  have p306 := single ha h306 i306 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st306.symm (xs:=[]) rfl
  have h309 : Ready e a s309 309 := h306.move pc306 l306 df306 m306 .r8 (by simp [sysvCalleeSaved])
    r306 (by rw [r306 _ (by decide)];exact h306.slot)
  have x306 : s309.regs.get .r8 = addr (0) := by exact d306
  have b309 : s309.mem.read = s.mem.read := by rw [m306];exact b306
  exact ⟨_,
    h309,
    (((p293.join p298).join p301).join p306),
    b309,
    (by rw [r306 .rdi (by decide), r301 .rdi (by decide), x298]),
    (by rw [r306 .rsi (by decide),r301 .rsi (by decide),r298 .rsi (by decide),r293 .rsi (by decide),grsi] <;> rfl),
    (by rw [r306 .rdx (by decide),x301] <;> rfl),
    (by rw [r306 .rcx (by decide), r301 .rcx (by decide), r298 .rcx (by decide), r293 .rcx (by decide), grcx]),
    x306⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
