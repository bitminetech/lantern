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

def queueLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : Log := [
    entry e 142 i142,
    entry e 145 i145]

def queueData (_e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : List DataAccess := [
    ]


theorem runQueue (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.queue idx pos acc))
    (_orig : s.mem.read = m)
    (h : Ready e a s 142)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.state+a.start+40*pos))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.count-pos))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if pos = a.count then 169 else 147) ∧
      Segment e s t (queueLog e a idx pos acc) (queueData e a idx pos acc) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.state+a.start+40*pos) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.count-pos) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (acc) := by
  let s142 := s
  have h142 : Ready e a s142 142 := h
  have b142 : s142.mem.read = s.mem.read := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  generalize st142 : step i142 s142 = s145
  obtain ⟨pc142,l142,df142,m142,zf142,r142⟩ := exec142 h142.live st142.symm
  have p142 := single ha h142 i142 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st142.symm (xs:=[]) rfl
  have h145 : Ready e a s145 145 := h142.store pc142 l142 df142 r142 (by unfold Frame;rw [m142];exact h142.frame) rfl
  have b145 : s145.mem.read = s.mem.read := by rw [m142]
  obtain ⟨s147,h147,p145,m145,r145⟩ := branch145 ha h145 (pos = a.count) (by
      simp only [Cc.eval,zf142];erw [grcx];rw [beq_iff_eq];exact (addrZero (d:=a.count-pos) (by have := bounds he;omega)).trans (by omega))
  have b147 : s147.mem.read = s.mem.read := by rw [m145];exact b145
  exact ⟨_,
    h147,
    (p142.join p145),
    b147,
    (by rw [r145, r142, grdi]),
    (by rw [r145, r142, grsi]),
    (by rw [r145, r142, grdx]),
    (by rw [r145, r142, grcx]),
    (by rw [r145, r142, gr8]),
    (by rw [r145, r142, gr9]),
    (by rw [r145, r142, gr10]),
    (by rw [r145, r142, gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
