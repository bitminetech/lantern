import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Loop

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

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule m a last path)
    (h : Ready e a s 0) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.number))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (grcx : s.regs.get .rcx = addr (a.scratch))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (returnAt last) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8⟩ := runScratch ha he h orig grdi grsi grdx grcx gr8
  cases sched with
  | short low =>
    rw [ite_eq_left low] at h1
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runShort ha h1
    have same := b9.trans b1
    refine ⟨s9,h9,p1.join (p9),fun q _ => congrFun same q,⟨?_,fun _ hs => Lantern.Reference.GetValidatorsSweepWithdrawals.agreement he hs⟩⟩
    rw [v9_rax,ite_eq_right (Nat.not_le.mpr low)]
    exact ⟨rfl,same⟩
  | invalid enough bad =>
    rw [ite_eq_right (Nat.not_lt.mpr enough)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_r8⟩ := runLimit ha he h1 b1 v1_rdi v1_rsi v1_rdx v1_r8
    have pos : 0 < limit a := by unfold limit maxCount;cases a.preset <;> decide
    rw [ite_eq_left (show limit a-1 < a.used by omega)] at h2
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runInvalid ha h2
    have same := b9.trans b2
    refine ⟨s9,h9,p1.join (p2.join (p9)),fun q _ => congrFun same q,⟨?_,fun _ hs => Lantern.Reference.GetValidatorsSweepWithdrawals.agreement he hs⟩⟩
    rw [v9_rax,ite_eq_left enough,expected,ite_eq_right (Nat.not_lt.mpr bad)]
    exact ⟨rfl,same⟩
  | run enough valid main =>
    rw [ite_eq_right (Nat.not_lt.mpr enough)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_r8⟩ := runLimit ha he h1 b1 v1_rdi v1_rsi v1_rdx v1_r8
    rw [ite_eq_right (show ¬limit a-1 < a.used by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8⟩ := runInit ha he h2 b2 v2_rdi v2_rsi v2_rdx v2_r8
    have small : (#[] : Array Withdrawal).size ≤ limit a := by simp
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9⟩ := runPrep ha he b3 small h3 v3_rdi v3_rdx v3_r8
    have pub4 : Published m a s4.mem.read #[] (UInt64.ofNat a.first) 0 := by rw [b4];exact b3
    obtain ⟨s5,h5,p5,b5,proof⟩ := traverse ha he (Nat.le_of_lt valid) main (Nat.zero_add _) he.startLt pub4 small h4 v4_rdi v4_rdx v4_r8 v4_r9
    refine ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,⟨?_,fun _ hs => Lantern.Reference.GetValidatorsSweepWithdrawals.agreement he hs⟩⟩
    rw [ite_eq_left enough,expected,ite_eq_left valid]
    apply postNormal
    rw [main.value]
    exact proof

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
