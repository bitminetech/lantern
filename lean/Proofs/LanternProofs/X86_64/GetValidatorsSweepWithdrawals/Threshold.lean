import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Credentials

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

theorem capPath (ha : admitted e m a) (he : Entry m a)
    (safe : sum.toNat ≤ balance m a idx) (hi : idx < a.validators)
    (yes : accepts m a idx) (early : epoch a < due m a idx)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 229)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat)) :
    ∃ t, Ready e a t (if effective m a idx ≠ ceilingAt m a idx then 449 else 358) ∧
      Segment e s t (eventsLog e a (threshold m a idx)) (eventsData e a (threshold m a idx)) ∧
      Published m a t.mem.read ws next k ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr ((net m a idx sum).toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (ceilingAt m a idx) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx⟩ := credentialsPath ha he safe hi pub small h grdi grdx gr8 gr9 gr11 grsi
  rw [ite_eq_left yes] at h1
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx⟩ := runDue (amount:=net m a idx sum) ha he b1 small hi h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx
  have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact b1
  rw [ite_eq_left early] at h2
  obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx,v3_r10⟩ := runCap (amount:=net m a idx sum) ha he pub2 small hi h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx
  have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
  unfold threshold
  by_cases flag : prefixByte m a idx = 1
  · rw [ite_eq_left flag] at h3
    have size : ceilingAt m a idx = 32000000000 := by simp [ceilingAt,flag]
    rw [← size] at v3_r10
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rdx,v5_r8,v5_r9,v5_r11,v5_rsi,v5_rcx,v5_r10⟩ := runEffectiveTest (amount:=net m a idx sum) ha he pub3 small hi h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r11 v3_rsi v3_rcx v3_r10
    have pub5 : Published m a s5.mem.read ws next k := by rw [b5];exact pub3
    simp only [ite_eq_left flag,List.append_assoc,List.nil_append,List.cons_append]
    exact ⟨s5,h5,(by rw [appLog,appData];exact p1.join (p2.join (p3.join (p5)))),pub5,v5_rdi,v5_rdx,v5_r8,v5_r9,v5_r11,v5_rsi,v5_rcx,v5_r10⟩
  · rw [ite_eq_right flag] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r11,v4_rsi,v4_rcx,v4_r10⟩ := runGrow (amount:=net m a idx sum) ha he pub3 small h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r11 v3_rsi v3_rcx v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    have size : ceilingAt m a idx = 2048000000000 := by
      unfold accepts at yes
      unfold lastPrefix at yes
      unfold ceilingAt
      split at yes <;> rename_i h
      · rw [ite_eq_left ⟨h,yes.resolve_left flag⟩]
      · exact (flag (yes.resolve_left flag)).elim
    rw [← size] at v4_r10
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rdx,v5_r8,v5_r9,v5_r11,v5_rsi,v5_rcx,v5_r10⟩ := runEffectiveTest (amount:=net m a idx sum) ha he pub4 small hi h4 v4_rdi v4_rdx v4_r8 v4_r9 v4_r11 v4_rsi v4_rcx v4_r10
    have pub5 : Published m a s5.mem.read ws next k := by rw [b5];exact pub4
    simp only [ite_eq_right flag,List.append_assoc,List.nil_append,List.cons_append]
    exact ⟨s5,h5,(by rw [appLog,appData];exact p1.join (p2.join (p3.join (p4.join (p5))))),pub5,v5_rdi,v5_rdx,v5_r8,v5_r9,v5_r11,v5_rsi,v5_rcx,v5_r10⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
