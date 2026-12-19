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
def advanceLog (e : Env) (_a : Args) : Log := [
    entry e 409 i409,
    entry e 416 i416,
    entry e 420 i420,
    entry e 424 i424]

def advanceData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runAdvance (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e a s 409)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a)) :
    ∃ t, Ready e a t 306 ∧
      Segment e s t (advanceLog e a) (advanceData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a (idx+1)) ∧
      t.regs.get .r8 = addr (a.validators-(idx+1)) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a (idx+1)) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) := by
  let s409 := s
  have h409 : Ready e a s409 409 := h
  have b409 : s409.mem.read = s.mem.read := rfl
  generalize st409 : step i409 s409 = s416
  obtain ⟨pc409,l409,df409,m409,cf409,d409,r409⟩ := exec409 h409.live st409.symm
  have p409 := single ha h409 i409 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st409.symm (xs:=[]) rfl
  have h416 : Ready e a s416 416 := h409.move pc409 l409 df409 m409 .rsi (by simp [sysvCalleeSaved])
    r409 (by rw [r409 _ (by decide)];exact h409.slot)
  have x409 : s416.regs.get .rsi = addr (record a (idx+1)) := by rw [d409,grsi];exact plusAddr (record a idx) (128) (record a (idx+1)) (by unfold record;omega)
  have b416 : s416.mem.read = s.mem.read := by rw [m409]
  generalize st416 : step i416 s416 = s420
  obtain ⟨pc416,l416,df416,m416,cf416,d416,r416⟩ := exec416 h416.live st416.symm
  have p416 := single ha h416 i416 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st416.symm (xs:=[]) rfl
  have h420 : Ready e a s420 420 := h416.move pc416 l416 df416 m416 .r9 (by simp [sysvCalleeSaved])
    r416 (by rw [r416 _ (by decide)];exact h416.slot)
  have x416 : s420.regs.get .r9 = addr (cell a (idx+1)) := by rw [d416,r409 .r9 (by decide),gr9];exact plusAddr (cell a idx) (8) (cell a (idx+1)) (by unfold cell;omega)
  have b420 : s420.mem.read = s.mem.read := by rw [m416];exact b416
  generalize st420 : step i420 s420 = s424
  obtain ⟨pc420,l420,df420,m420,d420,r420⟩ := exec420 h420.live st420.symm
  have p420 := single ha h420 i420 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st420.symm (xs:=[]) rfl
  have h424 : Ready e a s424 424 := h420.move pc420 l420 df420 m420 .r8 (by simp [sysvCalleeSaved])
    r420 (by rw [r420 _ (by decide)];exact h420.slot)
  have x420 : s424.regs.get .r8 = addr (a.validators-(idx+1)) := by rw [d420,r416 .r8 (by decide),r409 .r8 (by decide),gr8,decLeft hi]
  have b424 : s424.mem.read = s.mem.read := by rw [m420];exact b420
  obtain ⟨s426,h426,p424,m424,r424⟩ := back424 ha h424
  have b426 : s426.mem.read = s.mem.read := by rw [m424];exact b424
  exact ⟨_,
    h426,
    (((p409.join p416).join p420).join p424),
    b426,
    (by rw [r424, r420 .rcx (by decide), r416 .rcx (by decide), r409 .rcx (by decide), grcx]),
    (by rw [r424, r420 .rsi (by decide), r416 .rsi (by decide), x409]),
    (by rw [r424, x420]),
    (by rw [r424, r420 .rdi (by decide), r416 .rdi (by decide), r409 .rdi (by decide), grdi]),
    (by rw [r424, r420 .r9 (by decide), x416]),
    (by rw [r424, r420 .r10 (by decide), r416 .r10 (by decide), r409 .r10 (by decide), gr10]),
    (by rw [r424, r420 .r11 (by decide), r416 .r11 (by decide), r409 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
