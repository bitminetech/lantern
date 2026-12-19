import LanternProofs.X86_64.GetPendingPartialWithdrawals.Sum
import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.ClipPath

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

theorem pick (ha : admitted e m a) (he : Entry m a)
    (select : Select m a k idx ws next sum choice path) (hi : idx < a.validators)
    (hq : k < a.queued) (space : ws.size < limit a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 245)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat)) :
    ∃ t, Ready e a t (if choice.isSome then 435 else 477) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a t.mem.read ∧
      (∀ z, choice = some z → Published m a t.mem.read z.1 z.2 k ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k)) := by
  cases select with
  | under bad =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rax⟩ := runBalance ha he pub small hi h grdi grdx gr8 gr9 gr11 grsi
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_left bad] at h1
    exact ⟨s1,h1,p1,frame pub1 small,by simp⟩
  | gone safe off =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rax⟩ := runBalance ha he pub small hi h grdi grdx gr8 gr9 gr11 grsi
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (Nat.not_lt.mpr safe)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx⟩ := runExitTest ha he pub1 small safe hi h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rax
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_left off] at h2
    exact ⟨s2,h2,p1.join (p2),frame pub2 small,by intro z hz;cases hz;exact ⟨pub2,v2_rdi,v2_rdx,v2_r8,v2_r9⟩⟩
  | short safe live low =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rax⟩ := runBalance ha he pub small hi h grdi grdx gr8 gr9 gr11 grsi
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (Nat.not_lt.mpr safe)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx⟩ := runExitTest ha he pub1 small safe hi h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rax
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun ne => ne live)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx,v3_r10⟩ := runEffectiveTest (amount:=net m a idx sum) ha he pub2 small hi h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_left low] at h3
    exact ⟨s3,h3,p1.join (p2.join (p3)),frame pub3 small,by intro z hz;cases hz;exact ⟨pub3,v3_rdi,v3_rdx,v3_r8,v3_r9⟩⟩
  | low safe live ok smallAmt =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rax⟩ := runBalance ha he pub small hi h grdi grdx gr8 gr9 gr11 grsi
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (Nat.not_lt.mpr safe)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx⟩ := runExitTest ha he pub1 small safe hi h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rax
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun ne => ne live)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx,v3_r10⟩ := runEffectiveTest (amount:=net m a idx sum) ha he pub2 small hi h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_lt.mpr ok)] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r11,v4_rsi,v4_rcx,v4_r10⟩ := runExcess (amount:=net m a idx sum) ha he pub3 small h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r11 v3_rsi v3_rcx v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    rw [ite_eq_left smallAmt] at h4
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),frame pub4 small,by intro z hz;cases hz;exact ⟨pub4,v4_rdi,v4_rdx,v4_r8,v4_r9⟩⟩
  | extra safe live ok more send =>
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi,v1_rax⟩ := runBalance ha he pub small hi h grdi grdx gr8 gr9 gr11 grsi
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (Nat.not_lt.mpr safe)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_r11,v2_rsi,v2_rcx⟩ := runExitTest ha he pub1 small safe hi h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi v1_rax
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (fun ne => ne live)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r11,v3_rsi,v3_rcx,v3_r10⟩ := runEffectiveTest (amount:=net m a idx sum) ha he pub2 small hi h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_r11 v2_rsi v2_rcx
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (Nat.not_lt.mpr ok)] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r11,v4_rsi,v4_rcx,v4_r10⟩ := runExcess (amount:=net m a idx sum) ha he pub3 small h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r11 v3_rsi v3_rcx v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (Nat.not_le.mpr more)] at h4
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rdx,v5_r8,v5_r9,v5_r11,v5_rsi,v5_rcx⟩ := clipPath ha he hq more pub4 small h4 v4_rdi v4_rdx v4_r8 v4_r9 v4_r11 v4_rsi v4_rcx v4_r10
    obtain ⟨s6,h6,p6,b6,final⟩ := issuePayment ha he send hi space b5 small h5 v5_rdi v5_rdx v5_r8 v5_r9 v5_r11 v5_rsi v5_rcx
    have tail := p5.join p6
    rw [← appLog,← appData] at tail
    exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (tail)))),b6,final⟩

theorem visit (ha : admitted e m a) (he : Entry m a)
    (turn : Turn m a k idx ws next choice path) (hi : idx < a.validators)
    (hq : k < a.queued) (space : ws.size < limit a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 164)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (0))
    (grcx : s.regs.get .rcx = addr (a.prior))
    (gr10 : s.regs.get .r10 = addr (a.used)) :
    ∃ t, Ready e a t (if choice.isSome then 435 else 477) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a t.mem.read ∧
      (∀ z, choice = some z → Published m a t.mem.read z.1 z.2 k ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k)) := by
  cases turn with
  | fail total =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := sumAll ha he total pub small h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    exact ⟨s1,h1,p1,frame b1 small,by simp⟩
  | ok total select =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := sumAll ha he total pub small h grdi grdx gr8 gr9 gr11 grsi grcx gr10
    obtain ⟨v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r11,v1_rsi⟩ := regs _ rfl
    obtain ⟨s2,h2,p2,b2,final⟩ := pick ha he select hi hq space b1 small h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r11 v1_rsi
    exact ⟨s2,h2,(by rw [appLog,appData];exact p1.join p2),b2,final⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
