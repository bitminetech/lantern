import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Advance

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

theorem traverse (ha : admitted e m a) (he : Entry m a)
    (valid : a.used ≤ limit a) (sweep : Sweep m a n ws next idx k ans path)
    (fuel : k+n = visits a) (hi0 : idx < 2^64)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 74)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx)) :
    ∃ t, Ready e a t (returnAt (terminal ans)) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a t.mem.read ∧
      Post m a (t.regs.get .rax).toNat t.mem.read ans := by
  induction sweep generalizing s with
  | @endMax ws next idx k end0 =>
    change k+0 = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_rax⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_left end0] at h1
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runDone ha h1
    exact ⟨s9,h9,p1.join (p9),by rw [b9];exact frame pub1 small,by rw [v9_rax,b9];exact ⟨rfl,pub1⟩⟩
  | @endCount ws next idx k lt end0 =>
    change k+0 = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_rax⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9⟩ := runCount ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_rax
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_left end0] at h2
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runDone ha h2
    exact ⟨s9,h9,p1.join (p2.join (p9)),by rw [b9];exact frame pub2 small,by rw [v9_rax,b9];exact ⟨rfl,pub2⟩⟩
  | @full n ws next idx k stop =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_rax⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9⟩ := runCount ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_rax
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r10⟩ := runFull ha he pub2 small valid h2 v2_rdi v2_rdx v2_r8 v2_r9
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_left stop] at h3
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runDone ha h3
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p9))),by rw [b9];exact frame pub3 small,by rw [v9_rax,b9];exact ⟨rfl,pub3⟩⟩
  | @bad n ws next idx k room bad =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_rax⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9⟩ := runCount ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_rax
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r10⟩ := runFull ha he pub2 small valid h2 v2_rdi v2_rdx v2_r8 v2_r9
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr room)] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r10⟩ := runValid ha he pub3 small hi0 h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    rw [ite_eq_left bad] at h4
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runBad ha h4
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p9)))),by rw [b9];exact frame pub4 small,by rw [v9_rax];rfl⟩
  | @overflow n ws next idx k l room hi step =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_rax⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9⟩ := runCount ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_rax
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r10⟩ := runFull ha he pub2 small valid h2 v2_rdi v2_rdx v2_r8 v2_r9
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr room)] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r10⟩ := runValid ha he pub3 small hi0 h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (Nat.not_le.mpr hi)] at h4
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rdx,v5_r8,v5_r9,v5_r11,v5_rsi,v5_rcx,v5_r10⟩ := runOpen ha he pub4 small hi h4 v4_rdi v4_rdx v4_r8 v4_r9 v4_r10
    have pub5 : Published m a s5.mem.read ws next k := by rw [b5];exact pub4
    obtain ⟨s6,h6,p6,b6,info⟩ := visit ha he step hi (by omega) pub5 small h5 v5_rdi v5_rdx v5_r8 v5_r9 v5_r11 v5_rsi v5_rcx v5_r10
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runOverflow ha h6
    have tail : Segment e s5 s9 (eventsLog e a (l++[.overflow])) (eventsData e a (l++[.overflow])) := by rw [appLog,appData];exact p6.join p9
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (tail))))),by rw [b9];exact b6,by rw [v9_rax];rfl⟩
  | @more n ws next idx k l r v ans room hi step rest ih =>
    change k+(n+1) = min a.validators (maximum a) at fuel
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_rax⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9⟩ := runCount ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_rax
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r10⟩ := runFull ha he pub2 small valid h2 v2_rdi v2_rdx v2_r8 v2_r9
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_le.mpr room)] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r10⟩ := runValid ha he pub3 small hi0 h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (Nat.not_le.mpr hi)] at h4
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rdx,v5_r8,v5_r9,v5_r11,v5_rsi,v5_rcx,v5_r10⟩ := runOpen ha he pub4 small hi h4 v4_rdi v4_rdx v4_r8 v4_r9 v4_r10
    have pub5 : Published m a s5.mem.read ws next k := by rw [b5];exact pub4
    obtain ⟨s6,h6,p6,b6,info⟩ := visit ha he step hi (by omega) pub5 small h5 v5_rdi v5_rdx v5_r8 v5_r9 v5_r11 v5_rsi v5_rcx v5_r10
    obtain ⟨pub6,v6_rdi,v6_rdx,v6_r8,v6_r9⟩ := info _ rfl
    have room' := step.size
    have len := he.validatorsLt
    obtain ⟨s7,h7,p7,b7,v7_rdi,v7_rdx,v7_r8,v7_r9⟩ := advanceIndex ha he hi (by omega) pub6 (by omega) h6 v6_rdi v6_rdx v6_r8 v6_r9
    obtain ⟨s8,h8,p8,b8,endOk⟩ := ih (by change k+1+n = min a.validators (maximum a);omega) (by unfold advance;split <;> omega) b7 (by omega) h7 v7_rdi v7_rdx v7_r8 v7_r9
    have tail : Segment e s5 s8 (eventsLog e a (l++(advanceSteps a idx++r))) (eventsData e a (l++(advanceSteps a idx++r))) := by rw [appLog,appData,appLog,appData];exact p6.join (p7.join (p8))
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (tail))))),b8,endOk⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
