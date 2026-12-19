import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Traverse

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)

variable {path : Tape}

theorem prepare (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read 0)
    (h : Ready e a s 52)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (a.validators))
    (gr8 : s.regs.get .r8 = addr (current a)) :
    ∃ t, Ready e a t 90 ∧
      Segment e s t (eventsLog e a (setup a)) (eventsData e a (setup a)) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (a.validators) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .rdx = addr (recovery a) := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rcx,v1_r11,v1_r8,v1_rdx,v1_rax⟩ := runFinal ha he read h grdi grsi grcx gr11 gr8
  unfold setup
  by_cases c1 : a.finalized.toNat < current a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1,biasPtr,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rcx,v2_r11,v2_r8,v2_rdx⟩ := runDelay ha he c1 h1 v1_rdi v1_rsi v1_rcx v1_r11 v1_r8 v1_rdx v1_rax
    by_cases c2 : a.finalized.toNat+5 < current a
    · rw [ite_eq_left c2] at h2
      rw [ite_eq_left c2,recoveryOff c2]
      exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_rdi,v2_rsi,v2_rcx,v2_r11,v2_r8,v2_rdx⟩
    rw [ite_eq_right c2] at h2
    rw [ite_eq_right c2,recoveryOn c1 c2]
    have read2 : Progress m a s2.mem.read 0 := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rcx,v3_r11,v3_r8,v3_rdx⟩ := runRate ha he read2 h2 v2_rdi v2_rsi v2_rcx v2_r11 v2_r8 v2_rdx
    exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_rdi,v3_rsi,v3_rcx,v3_r11,v3_r8,v3_rdx⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1,biasPtr,ite_eq_right c1,recovery,ite_eq_right (fun h => c1 h.1)]
  obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rcx,v2_r11,v2_r8,v2_rdx⟩ := runInvalidTime ha he h1 v1_rdi v1_rsi v1_rcx v1_r11 v1_r8 v1_rdx
  exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_rdi,v2_rsi,v2_rcx,v2_r11,v2_r8,v2_rdx⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule a last path)
    (h : Ready e a s 0) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.config))
    (grdx : s.regs.get .rdx = addr (a.scratch))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t (returnAt last) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      (∀ q, ¬Writable a q → t.mem.read q = m q) ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  have read : Progress m a s.mem.read 0 := by rw [orig];exact Lantern.Proofs.ProcessInactivityUpdates.begin he
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rcx,v1_r11⟩ := runRoom ha he read h grdi grsi grdx grcx
  cases sched with
  | short low =>
    rw [ite_eq_left low] at h1
    obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runShort ha h1
    have same : s2.mem.read = m := by rw [b2,b1,orig]
    exact ⟨s2,h2,p1.join (p2),fun _ _ => congrFun same _,by rw [Result,ite_eq_right (Nat.not_le.mpr low),v2_rax];exact ⟨rfl,same⟩⟩
  | zero en hz =>
    rw [ite_eq_right (Nat.not_lt.mpr en)] at h1
    have read1 : Progress m a s1.mem.read 0 := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rcx,v2_r11,v2_r8⟩ := runGenesis ha he read1 h1 v1_rdi v1_rsi v1_rcx v1_r11
    rw [ite_eq_left hz] at h2
    obtain ⟨s3,h3,p3,b3,v3_rax⟩ := runDone ha he h2 v2_rcx
    rw [b2] at b3
    obtain ⟨output,stored,frame⟩ := read1.finish he (Nat.zero_le _) b3
    exact ⟨s3,h3,p1.join (p2.join (p3)),frame,by rw [Result,ite_eq_left en,v3_rax];exact ⟨rfl,.inl (success he (.inl hz) output (genesis hz stored))⟩⟩
  | @go last l en nz scan =>
    rw [ite_eq_right (Nat.not_lt.mpr en)] at h1
    have read1 : Progress m a s1.mem.read 0 := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rcx,v2_r11,v2_r8⟩ := runGenesis ha he read1 h1 v1_rdi v1_rsi v1_rcx v1_r11
    rw [ite_eq_right nz] at h2
    have read2 : Progress m a s2.mem.read 0 := by rw [b2,b1];exact read
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rcx,v3_r11,v3_r8,v3_rdx⟩ := prepare ha he read2 h2 v2_rdi v2_rsi v2_rcx v2_r11 v2_r8
    have read3 : Progress m a s3.mem.read 0 := by rw [b3,b2,b1];exact read
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r8,v4_r9,v4_r10,v4_r11⟩ := runInit ha he read3 h3 v3_rdi v3_rsi v3_rcx v3_r11 v3_r8 v3_rdx
    have read4 : Progress m a s4.mem.read 0 := by rw [b4,b3,b2,b1];exact read
    obtain ⟨s5,h5,p5,b5,res⟩ := traverseAll ha he en nz scan read4 (by intro i hi;omega) h4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r8 v4_r9 v4_r10 v4_r11
    rw [show eventsLog e a (.room :: .genesis :: _) = roomLog e a ++ (genesisLog e a ++ eventsLog e a _) from rfl,appLog]
    rw [show eventsData e a (.room :: .genesis :: _) = roomData e a ++ (genesisData e a ++ eventsData e a _) from rfl,appData]
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,res⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
