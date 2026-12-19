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

def beginkeyLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 29 i29]

def beginkeyData (_e : Env) (_a : Args) (_idx : Nat) : List DataAccess := [
    ]


theorem runBeginKey (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.beginKey idx))
    (_orig : s.mem.read = m)
    (h : Ready e a s 29)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.size - idx))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx)) :
    ∃ t, Ready e a t 32 ∧
      Segment e s t (beginkeyLog e a idx) (beginkeyData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.size - idx) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (0) := by
  let s29 := s
  have h29 : Ready e a s29 29 := h
  have b29 : s29.mem.read = s.mem.read := rfl
  have hi : idx < a.size := hp
  generalize st29 : step i29 s29 = s32
  obtain ⟨pc29,l29,df29,m29,d29,r29⟩ := exec29 h29.live st29.symm
  have p29 := single ha h29 i29 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st29.symm (xs:=[]) rfl
  have h32 : Ready e a s32 32 := h29.move pc29 l29 df29 m29 .r11 (by simp [sysvCalleeSaved])
    r29 (by rw [r29 _ (by decide)];exact h29.slot)
  have x29 : s32.regs.get .r11 = addr (0) := by exact d29
  have b32 : s32.mem.read = s.mem.read := by rw [m29]
  exact ⟨_,
    h32,
    p29,
    b32,
    (by rw [r29 .rdi (by decide), grdi]),
    (by rw [r29 .rsi (by decide), grsi]),
    (by rw [r29 .rdx (by decide), grdx]),
    (by rw [r29 .rcx (by decide), grcx]),
    (by rw [r29 .r8 (by decide), gr8]),
    (by rw [r29 .r9 (by decide), gr9]),
    (by rw [r29 .r10 (by decide), gr10]),
    x29⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
