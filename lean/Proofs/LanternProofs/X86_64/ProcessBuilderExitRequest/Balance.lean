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

def balanceLog (e : Env) (_a : Args) (_idx : Nat) (_acc : Nat) : Log := [
    entry e 203 i203,
    entry e 206 i206]

def balanceData (_e : Env) (_a : Args) (_idx : Nat) (_acc : Nat) : List DataAccess := [
    ]


theorem runBalance (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.balance idx acc))
    (_orig : s.mem.read = m)
    (h : Ready e a s 203)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.config))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if acc ≠ 0 then 229 else 208) ∧
      Segment e s t (balanceLog e a idx acc) (balanceData e a idx acc) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) := by
  let s203 := s
  have h203 : Ready e a s203 203 := h
  have b203 : s203.mem.read = s.mem.read := rfl
  obtain ⟨hi,small⟩ := hp
  unfold cap at small
  generalize st203 : step i203 s203 = s206
  obtain ⟨pc203,l203,df203,m203,zf203,r203⟩ := exec203 h203.live st203.symm
  have p203 := single ha h203 i203 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st203.symm (xs:=[]) rfl
  have h206 : Ready e a s206 206 := h203.store pc203 l203 df203 r203 (by unfold Frame;rw [m203];exact h203.frame) rfl
  have b206 : s206.mem.read = s.mem.read := by rw [m203]
  obtain ⟨s208,h208,p206,m206,r206⟩ := branch206 ha h206 (acc ≠ 0) (by
      simp only [Cc.eval,zf203];erw [gr11];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact not_congr (addrZero small))
  have b208 : s208.mem.read = s.mem.read := by rw [m206];exact b206
  exact ⟨_,
    h208,
    (p203.join p206),
    b208,
    (by rw [r206, r203, grdi]),
    (by rw [r206, r203, grdx]),
    (by rw [r206, r203, gr8]),
    (by rw [r206, r203, gr9])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
