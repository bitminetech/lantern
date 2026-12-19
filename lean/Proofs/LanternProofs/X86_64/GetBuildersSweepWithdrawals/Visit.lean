import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Sum
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Append

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuildersSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}

variable {res : Option UInt64} {xs : List Withdrawal}

variable {choice : Choice}

theorem pick (ha : admitted e m a) (he : Entry m a)
    (select : Select m a idx ws next sum choice path) (hi : idx < a.builders)
    (space : ws.size < limit a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 239)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat)) :
    ∃ t, Ready e a t (if choice.isSome then 377 else 431) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a t.mem.read ∧
      (∀ z, choice = some z → Published m a t.mem.read z.1 z.2 k ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx)) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rcx⟩ := runDue ha he pub small hi h grdi grdx gr8 gr9 gr11 grsi
  have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
  cases select with
  | later early =>
    rw [ite_eq_left early] at h1
    exact ⟨s1,h1,p1,frame pub1 small,by intro z hz;cases hz;exact ⟨pub1,v1_rdi,v1_rdx,v1_r8,v1_r9⟩⟩
  | empty now low =>
    rw [ite_eq_right (Nat.not_lt.mpr now)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx,v2_rax⟩ := runBalance ha he pub1 small hi h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_left low] at h2
    exact ⟨s2,h2,p1.join (p2),frame pub2 small,by intro z hz;cases hz;exact ⟨pub2,v2_rdi,v2_rdx,v2_r8,v2_r9⟩⟩
  | fail now pos last =>
    rw [ite_eq_right (Nat.not_lt.mpr now)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx,v2_rax⟩ := runBalance ha he pub1 small hi h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (Nat.not_le.mpr pos)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx,v3_r10,v3_rax⟩ := runCheck ha he pub2 small pos h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx v2_rax
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_left last] at h3
    exact ⟨s3,h3,p1.join (p2.join (p3)),frame pub3 small,by simp⟩
  | make now pos fit =>
    rw [ite_eq_right (Nat.not_lt.mpr now)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx,v2_rax⟩ := runBalance ha he pub1 small hi h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rcx
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (Nat.not_le.mpr pos)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx,v3_r10,v3_rax⟩ := runCheck ha he pub2 small pos h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx v2_rax
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (show next.toNat ≠ 2^64-1 by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9⟩ := appendRow ha he hi space fit pub3 h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r11 v3_rsi v3_rcx v3_r10 v3_rax
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),frame b4 (by rw [Array.size_push];omega),by intro z hz;cases hz;exact ⟨b4,v4_rdi,v4_rdx,v4_r8,v4_r9⟩⟩

theorem visit (ha : admitted e m a) (he : Entry m a)
    (turn : Turn m a idx ws next choice path) (hi : idx < a.builders)
    (space : ws.size < limit a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 158)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (0))
    (grcx : s.regs.get .rcx = addr (a.prior))
    (gr10 : s.regs.get .r10 = addr (a.used)) :
    ∃ t, Ready e a t (if choice.isSome then 377 else 431) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a t.mem.read ∧
      (∀ z, choice = some z → Published m a t.mem.read z.1 z.2 k ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx)) := by
  cases turn with
  | fail total =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := sumAll ha he total pub small h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    exact ⟨s1,h1,p1,frame b1 small,by simp⟩
  | ok total select =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := sumAll ha he total pub small h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    obtain ⟨v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi⟩ := regs _ rfl
    obtain ⟨s2,h2,p2,b2,final⟩ := pick ha he select hi space b1 small h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi
    exact ⟨s2,h2,(by rw [appLog,appData];exact p1.join p2),b2,final⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals
