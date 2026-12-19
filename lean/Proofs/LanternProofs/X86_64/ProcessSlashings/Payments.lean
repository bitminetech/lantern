import LanternProofs.X86_64.ProcessSlashings.Cost
import LanternProofs.X86_64.ProcessSlashings.Charge
import LanternProofs.SlashingPenaltySchedule
import LanternProofs.X86_64.ProcessSlashings.Checks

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

theorem paymentAll (ha : admitted e m a) (he : Entry m a) (ok : safe a)
    (read : Progress m a s.mem.read xs) (fuel : idx+n = a.validators)
    (h : Ready e a s 306)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a)) :
    ∃ t, Ready e a t (returnAt (payEnd a n idx)) ∧
      Segment e s t (eventsLog e a (payments a n idx xs)) (eventsData e a (payments a n idx xs)) ∧
      Unchanged m a t.mem.read ∧
      t.regs.get .rax = addr 0 ∧
      Settled m a idx xs t.mem.read := by
  induction n generalizing idx xs s with
  | zero =>
    have eq : idx = a.validators := by omega
    subst idx
    obtain ⟨s1,h1,p1,b1,v1_rcx,v1_rsi,v1_r8,v1_rdi,v1_r9,v1_r10,v1_r11⟩ := runScan ha he h grcx grsi gr8 grdi gr9 gr10 gr11
    rw [ite_eq_left (by omega)] at h1
    have read1 : Progress m a s1.mem.read xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runDone ha he h1 v1_rcx
    obtain ⟨fr,pub⟩ := publishResult he read1 b2
    exact ⟨s2,h2,p1.join (p2),fr,v2_rax,⟨xs,0,.done xs,pub⟩⟩
  | succ n ih =>
    have hi : idx < a.validators := by omega
    rw [payEnd,payments]
    obtain ⟨s1,h1,p1,b1,v1_rcx,v1_rsi,v1_r8,v1_rdi,v1_r9,v1_r10,v1_r11⟩ := runScan ha he h grcx grsi gr8 grdi gr9 gr10 gr11
    rw [ite_eq_right (by omega)] at h1
    have read1 : Progress m a s1.mem.read xs := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rcx,v2_rsi,v2_r8,v2_rdi,v2_r9,v2_r10,v2_r11⟩ := checkDue ha he read1 hi h1 v1_rcx v1_rsi v1_r8 v1_rdi v1_r9 v1_r10 v1_r11
    by_cases c2 : selected a idx = true
    · rw [ite_eq_left c2] at h2
      rw [ite_eq_left c2,ite_eq_left c2]
      obtain ⟨s3,h3,p3,b3,v3_rcx,v3_rsi,v3_r8,v3_rdi,v3_r9,v3_r10,v3_r11,amt⟩ := calculate ha he b2 hi ok h2 v2_rcx v2_rsi v2_r8 v2_rdi v2_r9 v2_r10 v2_r11
      by_cases c3 : valid a idx
      · rw [ite_eq_left c3] at h3
        rw [ite_eq_left c3,ite_eq_left c3]
        obtain ⟨s4,h4,p4,b4,v4_rcx,v4_rsi,v4_r8,v4_rdi,v4_r9,v4_r10,v4_r11⟩ := applyDebit ha he b3 hi c3 h3 v3_rcx v3_rsi v3_r8 v3_rdi v3_r9 v3_r10 v3_r11 (amt c3)
        obtain ⟨s5,h5,p5,b5,v5_rcx,v5_rsi,v5_r8,v5_rdi,v5_r9,v5_r10,v5_r11⟩ := runAdvance ha he hi h4 v4_rcx v4_rsi v4_r8 v4_rdi v4_r9 v4_r10 v4_r11
        rw [← b5] at b4
        obtain ⟨s6,h6,p6,b6,status,res⟩ := ih (idx:=idx+1) b4 (by omega) h5 v5_rcx v5_rsi v5_r8 v5_rdi v5_r9 v5_r10 v5_r11
        rw [show eventsLog e a (.scan :: _) = scanLog e a ++ eventsLog e a _ from rfl,appLog,appLog,appLog,show eventsData e a (.scan :: _) = scanData e a ++ eventsData e a _ from rfl,appData,appData,appData]
        exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,status,res.charge hi c2 c3⟩
      rw [ite_eq_right c3] at h3
      rw [ite_eq_right c3,ite_eq_right c3]
      obtain ⟨s4,h4,p4,b4,v4_rax⟩ := runInvalid ha he h3 v3_rcx
      obtain ⟨fr,pub⟩ := publishResult he b3 b4
      rw [show eventsLog e a (.scan :: _) = scanLog e a ++ eventsLog e a _ from rfl,appLog,appLog,show eventsData e a (.scan :: _) = scanData e a ++ eventsData e a _ from rfl,appData,appData]
      exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),fr,v4_rax,⟨xs,4,.overflow hi c2 c3,pub⟩⟩
    rw [ite_eq_right c2] at h2
    rw [ite_eq_right c2,ite_eq_right c2]
    obtain ⟨s3,h3,p3,b3,v3_rcx,v3_rsi,v3_r8,v3_rdi,v3_r9,v3_r10,v3_r11⟩ := runAdvance ha he hi h2 v2_rcx v2_rsi v2_r8 v2_rdi v2_r9 v2_r10 v2_r11
    rw [← b3] at b2
    obtain ⟨s4,h4,p4,b4,status,res⟩ := ih (idx:=idx+1) b2 (by omega) h3 v3_rcx v3_rsi v3_r8 v3_rdi v3_r9 v3_r10 v3_r11
    rw [show eventsLog e a (.scan :: _) = scanLog e a ++ eventsLog e a _ from rfl,appLog,show eventsData e a (.scan :: _) = scanData e a ++ eventsData e a _ from rfl,appData]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,status,res.skip hi (by simpa using c2)⟩

end Lantern.Proofs.X86_64.ProcessSlashings
