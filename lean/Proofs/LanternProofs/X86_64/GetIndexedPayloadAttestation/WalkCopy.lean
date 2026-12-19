import LanternProofs.PayloadIndexSchedule
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Logs

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

theorem walkCopy (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (fuel : idx+n = 6)
    (read : Copied m a s.mem.read (3 * idx))
    (h : Ready e a s (if idx < 6 then 205 else 241))
    (grdi : s.regs.get .rdi = addr (a.out+168))
    (grsi : s.regs.get .rsi = addr (payloadAddr a (3 * idx)))
    (grdx : s.regs.get .rdx = addr (dest a (3 * idx)))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (6 - idx)) :
    ∃ t, Ready e a t 241 ∧
      Segment e s t (eventsLog e a (moveWords n idx)) (eventsData e a (moveWords n idx)) ∧
      Copied m a t.mem.read (3*6) ∧
      t.regs.get .rdi = addr (a.out+168) ∧
      t.regs.get .rsi = addr (payloadAddr a (3*6)) ∧
      t.regs.get .rdx = addr (dest a (3*6)) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (6-6) := by
  induction n generalizing s idx with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst idx
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact ⟨s,h,⟨.nil _,(by intro x hx;cases hx),rfl,(by intro x hx;cases hx)⟩,read,grdi,grsi,grdx,grcx,gr10⟩
  | succ n ih =>
    have hi : idx < 6 := by omega
    rw [ite_eq_left hi] at h
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r10,v1_r9,v1_r11⟩ := runFirst ha he read.frame en hit hi h grdi grsi grdx grcx gr10
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r10,v2_r11⟩ := runSecond ha he en hit hi h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r10 v1_r9 v1_r11
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r10⟩ := runThird ha he en hit hi h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r10 v2_r11
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r10⟩ := runRotate ha he hi h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r10
    have r1 := read.push he en hit (by omega) b1
    have r2 := r1.push he en hit (by omega) b2
    have r3 := r2.push he en hit (by omega) b3
    have read4 : Copied m a s4.mem.read (3*(idx+1)) := by
      rw [b4,show 3*(idx+1) = 3 * idx+2+1 by omega]
      exact r3
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r10⟩ := ih (by omega) read4 h4 v4_rdi v4_rsi v4_rdx v4_rcx v4_r10
    rw [moveWords]
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r10⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
