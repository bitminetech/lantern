import LanternProofs.PayloadIndexSchedule
import LanternProofs.X86_64.GetIndexedPayloadAttestation.WalkBits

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

theorem walkGroups (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (fuel : j+n = groups a.preset)
    (read : Progress m a s.mem.read (pos a j 0))
    (h : Ready e a s (if j < groups a.preset then 108 else 162))
    (grdi : s.regs.get .rdi = addr (seat a (pos a j 0)))
    (grsi : s.regs.get .rsi = addr (maskAddr a j))
    (grdx : s.regs.get .rdx = addr (cell a (selected a (pos a j 0)).length))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (groups a.preset - j)) :
    ∃ t, Ready e a t 162 ∧
      Segment e s t (eventsLog e a (collect a n j)) (eventsData e a (collect a n j)) ∧
      Progress m a t.mem.read (pos a (groups a.preset) 0) ∧
      t.regs.get .rdi = addr (seat a (pos a (groups a.preset) 0)) ∧
      t.regs.get .rsi = addr (maskAddr a (groups a.preset)) ∧
      t.regs.get .rdx = addr (cell a (selected a (pos a (groups a.preset) 0)).length) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (groups a.preset-(groups a.preset)) := by
  induction n generalizing s j with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst j
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact ⟨s,h,⟨.nil _,(by intro x hx;cases hx),rfl,(by intro x hx;cases hx)⟩,read,grdi,grsi,grdx,grcx,gr10⟩
  | succ n ih =>
    have hj : j < groups a.preset := by omega
    rw [ite_eq_left hj] at h
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r10,v1_r8,v1_r9⟩ := runLoad ha he read.frame hj h grdi grsi grdx grcx gr10
    have read1 : Progress m a s1.mem.read (pos a j 0) := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r10⟩ := walkBits ha he en hit hj (k:=0) (n:=bits a.preset) (by omega) read1 (by rw [ite_eq_left (sizes a).2.2.1];exact h1) v1_rdi v1_rsi v1_rdx v1_rcx v1_r10 (by rw [mask,Nat.shiftRight_zero];exact v1_r8) v1_r9
    rw [posEnd] at b2 v2_rdi v2_rdx
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r10⟩ := runBump ha he hj h2 v2_rdi v2_rsi v2_rdx v2_rcx v2_r10
    have read3 : Progress m a s3.mem.read (pos a (j+1) 0) := by rw [b3];exact b2
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r10⟩ := ih (by omega) read3 h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r10
    rw [collect,appLog,appData,appLog,appData]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r10⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
