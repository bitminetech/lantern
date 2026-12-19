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

def hitLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 53 i53]

def hitData (_e : Env) (_a : Args) (_idx : Nat) : List DataAccess := [
    ]


theorem runHit (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.hit idx))
    (_orig : s.mem.read = m)
    (h : Ready e a s 53)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (_grcx : s.regs.get .rcx = addr (a.size - idx))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx)) :
    ∃ t, Ready e a t 69 ∧
      Segment e s t (hitLog e a idx) (hitData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) := by
  let s53 := s
  have h53 : Ready e a s53 53 := h
  have b53 : s53.mem.read = s.mem.read := rfl
  have hi : idx < a.size := hp
  obtain ⟨s55,h55,p53,m53,r53⟩ := back53 ha h53
  have b55 : s55.mem.read = s.mem.read := by rw [m53]
  exact ⟨_,
    h55,
    p53,
    b55,
    (by rw [r53, grdi]),
    (by rw [r53, grsi]),
    (by rw [r53, grdx]),
    (by rw [r53, gr8]),
    (by rw [r53, gr9]),
    (by rw [r53, gr10])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
