import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Sum

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}

variable {res : Option UInt64} {xs : List Withdrawal}

variable {choice : Choice} {amount : UInt64}

theorem credentialsPath (ha : admitted e m a) (he : Entry m a)
    (safe : sum.toNat ≤ balance m a idx) (hi : idx < a.validators)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 229)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat)) :
    ∃ t, Ready e a t (if accepts m a idx then 307 else 449) ∧
      Segment e s t (eventsLog e a (credentials m a idx)) (eventsData e a (credentials m a idx)) ∧
      Published m a t.mem.read ws next k ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr ((net m a idx sum).toNat) ∧
      t.regs.get .rcx = addr (source a idx) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rax⟩ := runBalance ha he pub small hi h grdi grdx gr8 gr9 gr11 grsi
  have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
  rw [ite_eq_right (Nat.not_lt.mpr safe)] at h1
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx,v2_rax⟩ := runPrefixTest ha he pub1 small safe hi h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rax
  have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
  unfold credentials accepts
  by_cases flag : prefixByte m a idx = 1
  · rw [ite_eq_left flag] at h2
    simp only [flag, true_or, ite_true]
    exact ⟨s2,h2,p1.join (p2),pub2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx⟩
  · rw [ite_eq_right flag] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx⟩ := runOther (amount:=net m a idx sum) ha he pub2 small h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx v2_rax
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    simp only [flag,false_or,ite_false]
    by_cases alt : prefixByte m a idx = lastPrefix a.era
    · rw [ite_eq_right (fun h => h alt)] at h3
      simp only [ite_eq_left alt]
      exact ⟨s3,h3,p1.join (p2.join (p3)),pub3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx⟩
    · rw [ite_eq_left alt] at h3
      simp only [ite_eq_right alt]
      exact ⟨s3,h3,p1.join (p2.join (p3)),pub3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
