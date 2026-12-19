import LanternProofs.SlashingPenaltySchedule
import LanternProofs.X86_64.ProcessSlashings.Groups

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
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}

variable {path : Tape}

theorem settleAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (orig : s.mem.read = m)
    (h : Ready e a s 100)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (total a)) :
    ∃ t, Ready e a t (returnAt (scaledEnd a)) ∧
      Segment e s t (eventsLog e a (settle a)) (eventsData e a (settle a)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rcx,v1_r11,v1_rax⟩ := runFloor ha he ok h grdi grcx gr11
  unfold settle
  by_cases c1 : 1000000000 ≤ total a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rcx,v2_r11,v2_r8,v2_rsi,v2_rax⟩ := runSetup ha he h1 v1_rdi v1_rcx (by rw [stake,Nat.max_eq_right c1];exact v1_r11)
    have o2 : s2.mem.read = m := by rw [b2,b1,orig]
    have ht : Ready e a s2 (if 0 < window a.preset then 129 else 193) := by rw [ite_eq_left (by have := bounds he;omega)];exact h2
    obtain ⟨s3,h3,p3,b3,res⟩ := groupAll ha he en ok (grouped a) (acc:=0) (by decide) (by rw [Nat.zero_add,show 4*(window a.preset / 4) = window a.preset by have := grouped a;omega];rfl) o2 ht v2_rdi v2_rcx v2_r11 v2_r8 v2_rsi v2_rax
    exact ⟨s3,h3,p1.join (p2.join (p3)),b3,res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rcx,v2_r11⟩ := runRaise ha he h1 v1_rdi v1_rcx v1_rax
  obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rcx,v3_r11,v3_r8,v3_rsi,v3_rax⟩ := runSetup ha he h2 v2_rdi v2_rcx (by rw [stake,Nat.max_eq_left (by omega)];exact v2_r11)
  have o3 : s3.mem.read = m := by rw [b3,b2,b1,orig]
  have ht : Ready e a s3 (if 0 < window a.preset then 129 else 193) := by rw [ite_eq_left (by have := bounds he;omega)];exact h3
  obtain ⟨s4,h4,p4,b4,res⟩ := groupAll ha he en ok (grouped a) (acc:=0) (by decide) (by rw [Nat.zero_add,show 4*(window a.preset / 4) = window a.preset by have := grouped a;omega];rfl) o3 ht v3_rdi v3_rcx v3_r11 v3_r8 v3_rsi v3_rax
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩

end Lantern.Proofs.X86_64.ProcessSlashings
