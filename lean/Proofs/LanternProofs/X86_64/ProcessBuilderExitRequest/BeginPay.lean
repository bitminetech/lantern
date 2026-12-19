import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.X86_64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def beginpayLog (e : Env) (a : Args) (_idx : Nat) (_acc : Nat) : Log := [
    entry e 169 (i169 a.preset),
    entry e 176 (i176 a.preset)]

def beginpayData (_e : Env) (_a : Args) (_idx : Nat) (_acc : Nat) : List DataAccess := [
    ]


theorem runBeginPay (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.beginPay idx acc))
    (_orig : s.mem.read = m)
    (h : Ready e a s 169)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.config))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t 181 ∧
      Segment e s t (beginpayLog e a idx acc) (beginpayData e a idx acc) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (payBase a+56*0) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (length a-0) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (acc) := by
  let s169 := s
  have h169 : Ready e a s169 169 := h
  have b169 : s169.mem.read = s.mem.read := rfl
  obtain ⟨hi,small⟩ := hp
  unfold cap at small
  generalize st169 : step (i169 a.preset) s169 = s176
  obtain ⟨pc169,l169,df169,m169,d169,r169⟩ := exec169 a.preset h169.live st169.symm
  have p169 := single ha h169 (i169 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st169.symm (xs:=[]) rfl
  have h176 : Ready e a s176 176 := h169.move pc169 l169 df169 m169 .rsi (by simp [sysvCalleeSaved])
    r169 (by rw [r169 _ (by decide)];exact h169.slot)
  have x169 : s176.regs.get .rsi = addr (payBase a) := by rw [d169,grdi];exact plusAddr _ _ _ rfl
  have b176 : s176.mem.read = s.mem.read := by rw [m169]
  generalize st176 : step (i176 a.preset) s176 = s181
  obtain ⟨pc176,l176,df176,m176,d176,r176⟩ := exec176 a.preset h176.live st176.symm
  have p176 := single ha h176 (i176 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st176.symm (xs:=[]) rfl
  have h181 : Ready e a s181 181 := h176.move pc176 l176 df176 m176 .rcx (by simp [sysvCalleeSaved])
    r176 (by rw [r176 _ (by decide)];exact h176.slot)
  have x176 : s181.regs.get .rcx = addr (length a) := by rw [d176];unfold length cfg;generalize a.preset = pr;cases pr <;> rfl
  have b181 : s181.mem.read = s.mem.read := by rw [m176];exact b176
  exact ⟨_,
    h181,
    (p169.join p176),
    b181,
    (by rw [r176 .rdi (by decide), r169 .rdi (by decide), grdi]),
    (by rw [r176 .rsi (by decide),x169];rfl),
    (by rw [r176 .rdx (by decide), r169 .rdx (by decide), grdx]),
    x176,
    (by rw [r176 .r8 (by decide), r169 .r8 (by decide), gr8]),
    (by rw [r176 .r9 (by decide), r169 .r9 (by decide), gr9]),
    (by rw [r176 .r10 (by decide), r169 .r10 (by decide), gr10]),
    (by rw [r176 .r11 (by decide), r169 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
