import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Advance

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

theorem traverse (ha : admitted e m a) (he : Entry m a)
    (valid : a.used ≤ limit a) (sweep : Sweep m a n ws next k ans path)
    (fuel : k+n = visits a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 77)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k)) :
    ∃ t, Ready e a t (returnAt (terminal ans)) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a t.mem.read ∧
      Post m a (t.regs.get .rax).toNat t.mem.read ans := by
  induction sweep generalizing s with
  | @done ws next k =>
    change k+0 = a.queued at fuel
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runDone ha h1
    exact ⟨s9,h9,p1.join (p9),by rw [b9];exact frame pub1 small,by rw [v9_rax,b9];exact ⟨rfl,pub1⟩⟩
  | @portionFull n ws next k stop =>
    change k+(n+1) = a.queued at fuel
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_rax⟩ := runCount ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_left stop] at h2
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runDone ha h2
    exact ⟨s9,h9,p1.join (p2.join (p9)),by rw [b9];exact frame pub2 small,by rw [v9_rax,b9];exact ⟨rfl,pub2⟩⟩
  | @full n ws next k lt stop =>
    change k+(n+1) = a.queued at fuel
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_rax⟩ := runCount ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r10⟩ := runFull ha he pub2 small valid h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_rax
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_left stop] at h3
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runDone ha h3
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p9))),by rw [b9];exact frame pub3 small,by rw [v9_rax,b9];exact ⟨rfl,pub3⟩⟩
  | @future n ws next k room early =>
    change k+(n+1) = a.queued at fuel
    unfold bound at room
    have hq : k < a.queued := by omega
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_rax⟩ := runCount ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r10⟩ := runFull ha he pub2 small valid h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_rax
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r10⟩ := runDue ha he pub3 small hq h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    rw [ite_eq_left early] at h4
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runDone ha h4
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p9)))),by rw [b9];exact frame pub4 small,by rw [v9_rax,b9];exact ⟨rfl,pub4⟩⟩
  | @bad n ws next k room time bad =>
    change k+(n+1) = a.queued at fuel
    unfold bound at room
    have hq : k < a.queued := by omega
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_rax⟩ := runCount ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r10⟩ := runFull ha he pub2 small valid h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_rax
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r10⟩ := runDue ha he pub3 small hq h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (by omega)] at h4
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rdx,v5_r8,v5_r9,v5_r10,v5_r11⟩ := runValid ha he pub4 small hq h4 v4_rdi v4_rdx v4_r8 v4_r9 v4_r10
    have pub5 : Published m a s5.mem.read ws next k := by rw [b5];exact pub4
    rw [ite_eq_left bad] at h5
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runBad ha h5
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p9))))),by rw [b9];exact frame pub5 small,by rw [v9_rax];rfl⟩
  | @overflow n ws next k l room time hi step =>
    change k+(n+1) = a.queued at fuel
    unfold bound at room
    have hq : k < a.queued := by omega
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_rax⟩ := runCount ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r10⟩ := runFull ha he pub2 small valid h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_rax
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r10⟩ := runDue ha he pub3 small hq h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (by omega)] at h4
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rdx,v5_r8,v5_r9,v5_r10,v5_r11⟩ := runValid ha he pub4 small hq h4 v4_rdi v4_rdx v4_r8 v4_r9 v4_r10
    have pub5 : Published m a s5.mem.read ws next k := by rw [b5];exact pub4
    rw [ite_eq_right (by omega)] at h5
    obtain ⟨s6,h6,p6,b6,v6_rdi,v6_rdx,v6_r8,v6_r9,v6_r11,v6_rsi,v6_rcx,v6_r10⟩ := runOpen (idx:=target m a k) ha he pub5 small h5 v5_rdi v5_rdx v5_r8 v5_r9 v5_r10 v5_r11
    have pub6 : Published m a s6.mem.read ws next k := by rw [b6];exact pub5
    obtain ⟨s7,h7,p7,b7,info⟩ := visit ha he step hi hq (by omega) pub6 small h6 v6_rdi v6_rdx v6_r8 v6_r9 v6_r11 v6_rsi v6_rcx v6_r10
    obtain ⟨s9,h9,p9,b9,v9_rax⟩ := runOverflow ha h7
    have tail : Segment e s6 s9 (eventsLog e a (l++[.overflow])) (eventsData e a (l++[.overflow])) := by rw [appLog,appData];exact p7.join p9
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (tail)))))),by rw [b9];exact b7,by rw [v9_rax];rfl⟩
  | @more n ws next k l r v ans room time hi step rest ih =>
    change k+(n+1) = a.queued at fuel
    unfold bound at room
    have hq : k < a.queued := by omega
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9⟩ := runBound ha he pub small h grdi grdx gr8 gr9
    have pub1 : Published m a s1.mem.read ws next k := by rw [b1];exact pub
    rw [ite_eq_right (by omega)] at h1
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rdx,v2_r8,v2_r9,v2_rax⟩ := runCount ha he pub1 small h1 v1_rdi v1_rdx v1_r8 v1_r9
    have pub2 : Published m a s2.mem.read ws next k := by rw [b2];exact pub1
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rdx,v3_r8,v3_r9,v3_r10⟩ := runFull ha he pub2 small valid h2 v2_rdi v2_rdx v2_r8 v2_r9 v2_rax
    have pub3 : Published m a s3.mem.read ws next k := by rw [b3];exact pub2
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rdx,v4_r8,v4_r9,v4_r10⟩ := runDue ha he pub3 small hq h3 v3_rdi v3_rdx v3_r8 v3_r9 v3_r10
    have pub4 : Published m a s4.mem.read ws next k := by rw [b4];exact pub3
    rw [ite_eq_right (by omega)] at h4
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rdx,v5_r8,v5_r9,v5_r10,v5_r11⟩ := runValid ha he pub4 small hq h4 v4_rdi v4_rdx v4_r8 v4_r9 v4_r10
    have pub5 : Published m a s5.mem.read ws next k := by rw [b5];exact pub4
    rw [ite_eq_right (by omega)] at h5
    obtain ⟨s6,h6,p6,b6,v6_rdi,v6_rdx,v6_r8,v6_r9,v6_r11,v6_rsi,v6_rcx,v6_r10⟩ := runOpen (idx:=target m a k) ha he pub5 small h5 v5_rdi v5_rdx v5_r8 v5_r9 v5_r10 v5_r11
    have pub6 : Published m a s6.mem.read ws next k := by rw [b6];exact pub5
    obtain ⟨s7,h7,p7,b7,info⟩ := visit ha he step hi hq (by omega) pub6 small h6 v6_rdi v6_rdx v6_r8 v6_r9 v6_r11 v6_rsi v6_rcx v6_r10
    obtain ⟨pub7,v7_rdi,v7_rdx,v7_r8,v7_r9⟩ := info _ rfl
    have room' := step.size
    have len := he.queuedLt
    obtain ⟨s8,h8,p8,b8,v8_rdi,v8_rdx,v8_r8,v8_r9⟩ := advanceIndex ha he (by omega) pub7 (by omega) h7 v7_rdi v7_rdx v7_r8 v7_r9
    obtain ⟨s9,h9,p9,b9,endOk⟩ := ih (by change k+1+n = a.queued;omega) b8 (by omega) h8 v8_rdi v8_rdx v8_r8 v8_r9
    have tail : Segment e s6 s9 (eventsLog e a (l++(.cycle :: .increment :: r))) (eventsData e a (l++(.cycle :: .increment :: r))) := by rw [appLog,appData];exact p7.join (p8.join (p9))
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (tail)))))),b9,endOk⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
