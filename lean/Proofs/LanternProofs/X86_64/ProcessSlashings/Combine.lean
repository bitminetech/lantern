import LanternProofs.SlashingPenaltySchedule
import LanternProofs.X86_64.ProcessSlashings.Payments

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

theorem enterAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : safe a)
    (orig : s.mem.read = m)
    (h : Ready e a s 263)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a)) :
    ∃ t, Ready e a t (returnAt (payEnd a a.validators 0)) ∧
      Segment e s t (eventsLog e a (enterPlan a)) (eventsData e a (enterPlan a)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rcx,v1_rsi,v1_r8,v1_rdi,v1_r9,v1_r10,v1_r11⟩ := runEnter ha he orig h grdi grcx gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  have pre : Progress m a s1.mem.read a.balances := by rw [o1];exact Lantern.Proofs.ProcessSlashings.begin he
  obtain ⟨s2,h2,p2,b2,status,res⟩ := paymentAll ha he ok pre (idx:=0) (Nat.zero_add _) h1 v1_rcx v1_rsi v1_r8 v1_rdi v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join (p2),b2,by rw [status];exact res.result he en ok⟩

theorem forkAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : safe a)
    (orig : s.mem.read = m)
    (h : Ready e a s 219)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (grax : s.regs.get .rax = addr (adjusted a)) :
    ∃ t, Ready e a t (returnAt (payEnd a a.validators 0)) ∧
      Segment e s t (eventsLog e a (forkPlan a)) (eventsData e a (forkPlan a)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  unfold forkPlan
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rcx,v1_r11,v1_r10⟩ := runFork ha he h grdi grcx gr11 grax
  by_cases c1 : modern a.fork = false
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,res⟩ := enterAll ha he en ok o1 h1 v1_rdi v1_rcx (by simp only [rate,c1,Bool.false_eq_true,↓reduceIte];exact v1_r10) (by simp only [divisor,c1,Bool.false_eq_true,↓reduceIte];exact v1_r11)
    exact ⟨s2,h2,p1.join (p2),b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have later : modern a.fork = true := by simpa using c1
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rcx,v2_r10,v2_r11⟩ := runRate ha he ok later h1 v1_rdi v1_rcx v1_r11 v1_r10
  have o2 : s2.mem.read = m := by rw [b2,b1,orig]
  obtain ⟨s3,h3,p3,b3,res⟩ := enterAll ha he en ok o2 h2 v2_rdi v2_rcx (by simp only [rate,later,↓reduceIte];exact v2_r10) (by simp only [divisor,later,↓reduceIte];exact v2_r11)
  exact ⟨s3,h3,p1.join (p2.join (p3)),b3,res⟩

theorem multiplyAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (activeOk : total a < 2^64) (small : raw a < 2^64)
    (orig : s.mem.read = m)
    (h : Ready e a s 193)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (grax : s.regs.get .rax = addr (raw a)) :
    ∃ t, Ready e a t (returnAt (scaledEnd a)) ∧
      Segment e s t (eventsLog e a (multiplyPlan a)) (eventsData e a (multiplyPlan a)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  unfold multiplyPlan scaledEnd
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rcx,v1_r11,v1_rax⟩ := runMultiply ha he small h grdi grcx gr11 grax
  by_cases c1 : 2^64 ≤ scaled a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1,ite_eq_left c1]
    have bad : ¬safe a := fun h => Nat.not_lt.mpr c1 h.2
    obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runInvalid ha he h1 v1_rcx
    have o1 : s1.mem.read = m := by rw [b1,orig]
    rw [o1] at b2
    obtain ⟨fr,res⟩ := overflow he en bad b2
    exact ⟨s2,h2,p1.join (p2),fr,by rw [v2_rax];exact res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1,ite_eq_right c1]
  have ok : safe a := ⟨activeOk,by omega⟩
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rcx,v2_r11,v2_rax⟩ := runCap ha he ok h1 v1_rdi v1_rcx v1_r11 v1_rax
  by_cases c2 : scaled a < stake a
  · rw [ite_eq_left c2] at h2
    rw [ite_eq_left c2]
    have o2 : s2.mem.read = m := by rw [b2,b1,orig]
    obtain ⟨s3,h3,p3,b3,res⟩ := forkAll ha he en ok o2 h2 v2_rdi v2_rcx v2_r11 (by rw [adjusted,Nat.min_eq_left (Nat.le_of_lt c2)];exact v2_rax)
    exact ⟨s3,h3,p1.join (p2.join (p3)),b3,res⟩
  rw [ite_eq_right c2] at h2
  rw [ite_eq_right c2]
  obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rcx,v3_r11,v3_rax⟩ := runLimit ha he h2 v2_rdi v2_rcx v2_r11
  have o3 : s3.mem.read = m := by rw [b3,b2,b1,orig]
  obtain ⟨s4,h4,p4,b4,res⟩ := forkAll ha he en ok o3 h3 v3_rdi v3_rcx v3_r11 (by rw [adjusted,Nat.min_eq_right (Nat.le_of_not_gt c2)];exact v3_rax)
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩

end Lantern.Proofs.X86_64.ProcessSlashings
