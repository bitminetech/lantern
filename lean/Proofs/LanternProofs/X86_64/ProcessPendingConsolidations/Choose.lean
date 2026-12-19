import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Logs

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}

variable {path : Tape}

theorem chooseAmount (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs) (hi : idx < a.count)
    (h : Ready e a s 85)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a))
    (gr11 : s.regs.get .r11 = addr (src a idx))
    (grax : s.regs.get .rax = addr (record a (src a idx)))
    (gr9 : s.regs.get .r9 = addr (dst a idx)) :
    ∃ t, Ready e a t 124 ∧
      Segment e s t (eventsLog e a (Lantern.Proofs.ProcessPendingConsolidations.choose a idx xs)) (eventsData e a (Lantern.Proofs.ProcessPendingConsolidations.choose a idx xs)) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) ∧
      t.regs.get .r11 = addr (cell a (src a idx)) ∧
      t.regs.get .r9 = addr (cell a (dst a idx)) ∧
      t.regs.get .rax = addr (moved a idx xs) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r11,v1_r9,v1_r10,v1_rax⟩ := runAmount ha he read hi h grdi grsi grdx grcx gr8 gr11 grax gr9
  unfold Lantern.Proofs.ProcessPendingConsolidations.choose
  by_cases c1 : effective a idx ≤ bal xs (src a idx)
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1,moved,Nat.min_eq_right c1]
    exact ⟨s1,h1,p1,by rw [b1],v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r11,v1_r9,v1_rax⟩
  rw [ite_eq_right c1] at h1
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r11,v2_r9,v2_r10,v2_rax⟩ := runLower ha he h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r11 v1_r9 v1_r10 v1_rax
  rw [ite_eq_right c1,moved,Nat.min_eq_left (by omega)]
  exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r11,v2_r9,v2_rax⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
