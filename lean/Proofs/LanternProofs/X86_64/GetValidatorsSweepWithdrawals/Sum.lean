import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scans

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

theorem sumAll (ha : admitted e m a) (he : Entry m a)
    (total : Total m a idx ws res path)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 148)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (0))
    (grcx : s.regs.get .rcx = addr (a.prior))
    (gr10 : s.regs.get .r10 = addr (a.used)) :
    ∃ t, Ready e a t (if res.isSome then 229 else 503) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Published m a t.mem.read ws next k ∧
      (∀ v0, res = some v0 →
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (v0.toNat)) := by
  have len : (prior m a).toList.length = a.used := by rw [Array.length_toList,priorSize]
  have count : (prior m a).toList.length < 2^64 := by rw [len];exact he.usedLt
  rw [← len] at gr10
  cases total with
  | failed first =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := scanP ha he first rfl count pub small h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    exact ⟨s1,h1,p1,b1,by simp⟩
  | both first second =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := scanP ha he first rfl count pub small h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    obtain ⟨v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi⟩ := regs _ rfl
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx,v2_r10⟩ := runSwitch ha he b1 small h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact b1
    have size : ws.toList.length < 2^64 := by rw [Array.length_toList];exact pub.count.1
    rw [← Array.length_toList] at v2_r10
    obtain ⟨s3,h3,p3,b3,final⟩ := scanW ha he second rfl size pub2 small h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx v2_r10
    exact ⟨s3,h3,(by rw [appLog,appData];exact p1.join (p2.join p3)),b3,final⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
