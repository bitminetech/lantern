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

def addressnextLog (e : Env) (_a : Args) (_idx : Nat) (_k : Nat) : Log := [
    entry e 112 i112,
    entry e 116 i116,
    entry e 120 i120]

def addressnextData (_e : Env) (_a : Args) (_idx : Nat) (_k : Nat) : List DataAccess := [
    ]


theorem runAddressNext (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.addressNext idx k))
    (_orig : s.mem.read = m)
    (h : Ready e a s 112)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (k)) :
    ∃ t, Ready e a t (if k+1 ≠ 20 then 100 else 122) ∧
      Segment e s t (addressnextLog e a idx k) (addressnextData e a idx k) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr ((k+1)) := by
  let s112 := s
  have h112 : Ready e a s112 112 := h
  have b112 : s112.mem.read = s.mem.read := rfl
  obtain ⟨hi,hk⟩ := hp
  generalize st112 : step i112 s112 = s116
  obtain ⟨pc112,l112,df112,m112,d112,r112⟩ := exec112 h112.live st112.symm
  have p112 := single ha h112 i112 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st112.symm (xs:=[]) rfl
  have h116 : Ready e a s116 116 := h112.move pc112 l112 df112 m112 .r11 (by simp [sysvCalleeSaved])
    r112 (by rw [r112 _ (by decide)];exact h112.slot)
  have x112 : s116.regs.get .r11 = addr (k+1) := by rw [d112,gr11];exact (plusAddr _ 1 _ rfl)
  have b116 : s116.mem.read = s.mem.read := by rw [m112]
  generalize st116 : step i116 s116 = s120
  obtain ⟨pc116,l116,df116,m116,zf116,r116⟩ := exec116 h116.live st116.symm
  have p116 := single ha h116 i116 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st116.symm (xs:=[]) rfl
  have h120 : Ready e a s120 120 := h116.store pc116 l116 df116 r116 (by unfold Frame;rw [m116];exact h116.frame) rfl
  have b120 : s120.mem.read = s.mem.read := by rw [m116];exact b116
  obtain ⟨s122,h122,p120,m120,r120⟩ := branch120 ha h120 (k+1 ≠ 20) (by
      simp only [Cc.eval,zf116];erw [x112];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact subNe (by omega) (by decide))
  have b122 : s122.mem.read = s.mem.read := by rw [m120];exact b120
  exact ⟨_,
    h122,
    ((p112.join p116).join p120),
    b122,
    (by rw [r120, r116, r112 .rdi (by decide), grdi]),
    (by rw [r120, r116, r112 .rsi (by decide), grsi]),
    (by rw [r120, r116, r112 .rdx (by decide), grdx]),
    (by rw [r120, r116, r112 .r8 (by decide), gr8]),
    (by rw [r120, r116, r112 .r9 (by decide), gr9]),
    (by rw [r120, r116, r112 .r10 (by decide), gr10]),
    (by rw [r120, r116, x112])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
