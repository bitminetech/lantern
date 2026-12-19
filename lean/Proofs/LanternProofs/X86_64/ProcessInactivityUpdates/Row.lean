import LanternProofs.X86_64.ProcessInactivityUpdates.Inspect
import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Adjust

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)

variable {path : Tape}

theorem doRow (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read idx) (hi : idx < a.validators) (nz : current a ≠ 0)
    (h : Ready e a s 129)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if bad a idx then 275 else 235) ∧
      Segment e s t (eventsLog e a (check a idx ++ visit a idx)) (eventsData e a (check a idx ++ visit a idx)) ∧
      Progress m a t.mem.read (if bad a idx then idx else idx+1) ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := inspect ha he read hi h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  have read1 : Progress m a s1.mem.read idx := by rw [b1];exact read
  unfold visit
  by_cases el : eligible a idx = true
  · rw [ite_eq_left el] at h1 ⊢
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11,score⟩ := adjust ha he read1 hi el h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
    by_cases err : bad a idx
    · simp only [ite_eq_left err,List.append_nil,appLog,appData] at h2 ⊢
      have read2 : Progress m a s2.mem.read idx := by rw [b2,b1];exact read
      exact ⟨s2,h2,p1.join (p2),read2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r8,v2_r9,v2_r10,v2_r11⟩
    simp only [ite_eq_right err,appLog,appData] at h2 ⊢
    have lim : scored a idx < 2^64 := Nat.lt_of_not_ge (fun large => err ⟨el,.inr large⟩)
    have eq : updated a idx = scored a idx - recovery a := by simp [updated,nz,el]
    have small : updated a idx < 2^64 := by omega
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r8,v3_r9,v3_r10,v3_r11,v3_rax⟩ := runRecover ha he lim h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r8 v2_r9 v2_r10 v2_r11 (score err)
    unfold writeScore
    by_cases ge : recovery a ≤ scored a idx
    · rw [ite_eq_left ge] at h3 ⊢
      obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11,v4_rax⟩ := runSub ha he ge h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_r10 v3_r11 v3_rax
      have val : s4.regs.get .rax = addr (updated a idx) := by rw [v4_rax,eq]
      obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r8,v5_r9,v5_r10,v5_r11⟩ := runStore ha he hi small h4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r8 v4_r9 v4_r10 v4_r11 val
      rw [b4,b3,b2] at b5
      exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),read1.push he hi b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r8,v5_r9,v5_r10,v5_r11⟩
    · rw [ite_eq_right ge] at h3 ⊢
      obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11,v4_rax⟩ := runClamp ha he h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r8 v3_r9 v3_r10 v3_r11
      have val : s4.regs.get .rax = addr (updated a idx) := by rw [v4_rax,eq,Nat.sub_eq_zero_of_le (by omega)]
      obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r8,v5_r9,v5_r10,v5_r11⟩ := runStore ha he hi small h4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r8 v4_r9 v4_r10 v4_r11 val
      rw [b4,b3,b2] at b5
      exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),read1.push he hi b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r8,v5_r9,v5_r10,v5_r11⟩
  have ok : ¬bad a idx := fun h => el h.1
  simp only [ite_eq_right el,ite_eq_right ok,List.append_nil] at h1 ⊢
  exact ⟨s1,h1,p1,read1.skip (by simpa using el),v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
