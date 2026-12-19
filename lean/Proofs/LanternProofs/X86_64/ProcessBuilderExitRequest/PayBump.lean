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

def paybumpLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : Log := [
    entry e 193 i193,
    entry e 197 i197,
    entry e 201 i201]

def paybumpData (_e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : List DataAccess := [
    ]


theorem runPayBump (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.bump true idx pos acc))
    (_orig : s.mem.read = m)
    (h : Ready e a s 193)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (payBase a+56*pos))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (length a-pos))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if pos+1 ≠ length a then 181 else 203) ∧
      Segment e s t (paybumpLog e a idx pos acc) (paybumpData e a idx pos acc) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (payBase a+56*(pos+1)) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (length a-(pos+1)) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (acc) := by
  let s193 := s
  have h193 : Ready e a s193 193 := h
  have b193 : s193.mem.read = s.mem.read := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  generalize st193 : step i193 s193 = s197
  obtain ⟨pc193,l193,df193,m193,d193,r193⟩ := exec193 h193.live st193.symm
  have p193 := single ha h193 i193 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st193.symm (xs:=[]) rfl
  have h197 : Ready e a s197 197 := h193.move pc193 l193 df193 m193 .rsi (by simp [sysvCalleeSaved])
    r193 (by rw [r193 _ (by decide)];exact h193.slot)
  have x193 : s197.regs.get .rsi = addr (payBase a+56*pos+56) := by rw [d193,grsi];exact (plusAddr _ 56 _ rfl)
  have b197 : s197.mem.read = s.mem.read := by rw [m193]
  generalize st197 : step i197 s197 = s201
  obtain ⟨pc197,l197,df197,m197,zf197,d197,r197⟩ := exec197 h197.live st197.symm
  have p197 := single ha h197 i197 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st197.symm (xs:=[]) rfl
  have h201 : Ready e a s201 201 := h197.move pc197 l197 df197 m197 .rcx (by simp [sysvCalleeSaved])
    r197 (by rw [r197 _ (by decide)];exact h197.slot)
  have x197 : s201.regs.get .rcx = addr (length a-(pos+1)) := by rw [d197,r193 .rcx (by decide),grcx,decLeft hj]
  have b201 : s201.mem.read = s.mem.read := by rw [m197];exact b197
  obtain ⟨s203,h203,p201,m201,r201⟩ := branch201 ha h201 (pos+1 ≠ length a) (by
      simp only [Cc.eval,zf197];erw [r193 .rcx (by decide),grcx,decLeft hj];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact not_congr ((addrZero (d:=length a-(pos+1)) (by have := bounds he;omega)).trans (by omega)))
  have b203 : s203.mem.read = s.mem.read := by rw [m201];exact b201
  exact ⟨_,
    h203,
    ((p193.join p197).join p201),
    b203,
    (by rw [r201, r197 .rdi (by decide), r193 .rdi (by decide), grdi]),
    (by rw [r201,r197 .rsi (by decide),x193];apply congrArg addr;omega),
    (by rw [r201, r197 .rdx (by decide), r193 .rdx (by decide), grdx]),
    (by rw [r201, x197]),
    (by rw [r201, r197 .r8 (by decide), r193 .r8 (by decide), gr8]),
    (by rw [r201, r197 .r9 (by decide), r193 .r9 (by decide), gr9]),
    (by rw [r201, r197 .r10 (by decide), r193 .r10 (by decide), gr10]),
    (by rw [r201, r197 .r11 (by decide), r193 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
