import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Issue

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetPendingPartialWithdrawals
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

theorem clipPath (ha : admitted e m a) (he : Entry m a)
    (hq : k < a.queued) (more : 32000000000 < amount.toNat)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 337)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (32000000000)) :
    ∃ t, Ready e a t 352 ∧
      Segment e s t (eventsLog e a (transferPath m a k amount)) (eventsData e a (transferPath m a k amount)) ∧
      Published m a t.mem.read ws next k ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr ((take m a k amount).toNat) ∧
      t.regs.get .rcx = addr (source a idx) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx,v1_rax⟩ := runReduce (amount:=amount) ha he pub small hq more h grdi grdx gr8 gr9 gr11 grsi grcx gr10
  have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
  have rq : (UInt64.ofNat (requested m a k)).toNat = requested m a k :=
    UInt64.toNat_ofNat_of_lt' (GetIndexForNewBuilder.u64At_lt _ _)
  unfold transferPath take
  by_cases fit : (amount-32000000000).toNat ≤ requested m a k
  · rw [ite_eq_left fit] at h1
    rw [ite_eq_left fit,UInt64.min_def,ite_eq_left (by rw [UInt64.le_iff_toNat_le,rq];exact fit)]
    exact ⟨s1,h1,p1,pub1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx⟩
  · rw [ite_eq_right fit] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx⟩ := runClip (amount:=amount-32000000000) ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx v1_rax
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right fit,UInt64.min_def,ite_eq_right (by rw [UInt64.le_iff_toNat_le,rq];omega),rq]
    exact ⟨s2,h2,p1.join (p2),pub2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
