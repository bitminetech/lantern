import LanternProofs.SlashingPenaltySchedule
import LanternProofs.X86_64.ProcessSlashings.Combine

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

theorem groupAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a)
    (activeOk : total a < 2^64) (fuel : idx+4*n = window a.preset) (small : acc < 2^64)
    (sumEq : acc+recent a (4*n) idx = raw a)
    (orig : s.mem.read = m)
    (h : Ready e a s (if idx < window a.preset then 129 else 193))
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (gr8 : s.regs.get .r8 = addr (window a.preset - idx))
    (grsi : s.regs.get .rsi = addr (slash a idx))
    (grax : s.regs.get .rax = addr (acc)) :
    ∃ t, Ready e a t (returnAt (scaledEnd a)) ∧
      Segment e s t (eventsLog e a (groups a n idx acc)) (eventsData e a (groups a n idx acc)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  induction n generalizing idx acc s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    rw [Nat.mul_zero,recent,Nat.add_zero] at sumEq
    subst acc
    exact multiplyAll ha he en activeOk small orig h grdi grcx gr11 grax
  | succ n ih =>
    have hi : idx+4 ≤ window a.preset := by omega
    rw [ite_eq_left (by omega)] at h
    rw [groups]
    rw [show 4*(n+1) = 4*n+4 by omega,recent,recent,recent,recent,show idx+1+1=idx+2 by omega,show idx+2+1=idx+3 by omega,show idx+3+1=idx+4 by omega] at sumEq
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rcx,v1_r11,v1_r8,v1_rsi,v1_rax⟩ := runRecent (idx:=idx) (acc:=acc) ha he orig hi small h grdi grcx gr11 gr8 grsi grax
    by_cases c1 : 2^64 ≤ acc+(a.slashes idx).toNat
    · rw [ite_eq_left c1] at h1
      rw [ite_eq_left c1]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runInvalid ha he h1 v1_rcx
      have o1 : s1.mem.read = m := by rw [b1,orig]
      rw [o1] at b2
      obtain ⟨fr,res⟩ := overflow he en bad b2
      exact ⟨s2,h2,p1.join (p2),fr,by rw [v2_rax];exact res⟩
    rw [ite_eq_right c1] at h1
    rw [ite_eq_right c1]
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rcx,v2_r11,v2_r8,v2_rsi,v2_rax⟩ := runRecent1 (idx:=idx) (acc:=acc+(a.slashes idx).toNat) ha he o1 hi (by omega) h1 v1_rdi v1_rcx v1_r11 v1_r8 v1_rsi v1_rax
    by_cases c2 : 2^64 ≤ acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat
    · rw [ite_eq_left c2] at h2
      rw [ite_eq_left c2]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨s3,h3,p3,b3,v3_rax⟩ := runInvalid ha he h2 v2_rcx
      have o2 : s2.mem.read = m := by rw [b2,b1,orig]
      rw [o2] at b3
      obtain ⟨fr,res⟩ := overflow he en bad b3
      exact ⟨s3,h3,p1.join (p2.join (p3)),fr,by rw [v3_rax];exact res⟩
    rw [ite_eq_right c2] at h2
    rw [ite_eq_right c2]
    have o2 : s2.mem.read = m := by rw [b2,b1,orig]
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rcx,v3_r11,v3_r8,v3_rsi,v3_rax⟩ := runRecent2 (idx:=idx) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat) ha he o2 hi (by omega) h2 v2_rdi v2_rcx v2_r11 v2_r8 v2_rsi v2_rax
    by_cases c3 : 2^64 ≤ acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat
    · rw [ite_eq_left c3] at h3
      rw [ite_eq_left c3]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨s4,h4,p4,b4,v4_rax⟩ := runInvalid ha he h3 v3_rcx
      have o3 : s3.mem.read = m := by rw [b3,b2,b1,orig]
      rw [o3] at b4
      obtain ⟨fr,res⟩ := overflow he en bad b4
      exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),fr,by rw [v4_rax];exact res⟩
    rw [ite_eq_right c3] at h3
    rw [ite_eq_right c3]
    have o3 : s3.mem.read = m := by rw [b3,b2,b1,orig]
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rcx,v4_r11,v4_r8,v4_rsi,v4_rax⟩ := runRecent3 (idx:=idx) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat) ha he o3 hi (by omega) h3 v3_rdi v3_rcx v3_r11 v3_r8 v3_rsi v3_rax
    by_cases c4 : 2^64 ≤ acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat+(a.slashes (idx+3)).toNat
    · rw [ite_eq_left c4] at h4
      rw [ite_eq_left c4]
      have ge : 2^64 ≤ scaled a := by have := rawLe a;omega
      rw [scaledEnd,ite_eq_left ge]
      have bad : ¬safe a := fun h => Nat.not_lt.mpr ge h.2
      obtain ⟨s5,h5,p5,b5,v5_rax⟩ := runInvalid ha he h4 v4_rcx
      have o4 : s4.mem.read = m := by rw [b4,b3,b2,b1,orig]
      rw [o4] at b5
      obtain ⟨fr,res⟩ := overflow he en bad b5
      exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),fr,by rw [v5_rax];exact res⟩
    rw [ite_eq_right c4] at h4
    rw [ite_eq_right c4]
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rcx,v5_r11,v5_r8,v5_rsi,v5_rax⟩ := runBump (idx:=idx) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat+(a.slashes (idx+3)).toNat) ha he hi h4 v4_rdi v4_rcx v4_r11 v4_r8 v4_rsi v4_rax
    have o5 : s5.mem.read = m := by rw [b5,b4,b3,b2,b1,orig]
    obtain ⟨s6,h6,p6,b6,res⟩ := ih (idx:=idx+4) (acc:=acc+(a.slashes idx).toNat+(a.slashes (idx+1)).toNat+(a.slashes (idx+2)).toNat+(a.slashes (idx+3)).toNat) (by omega) (by omega) (by omega) o5 h5 v5_rdi v5_rcx v5_r11 v5_r8 v5_rsi v5_rax
    exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,res⟩

end Lantern.Proofs.X86_64.ProcessSlashings
