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

theorem walkBits (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (hj : j < groups a.preset) (fuel : k+n = bits a.preset)
    (read : Progress m a s.mem.read (pos a j k))
    (h : Ready e a s (if k < bits a.preset then 117 else 152))
    (grdi : s.regs.get .rdi = addr (seat a (pos a j k)))
    (grsi : s.regs.get .rsi = addr (maskAddr a j))
    (grdx : s.regs.get .rdx = addr (cell a (selected a (pos a j k)).length))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (groups a.preset - j))
    (gr8 : s.regs.get .r8 = addr (mask a j k))
    (gr9 : s.regs.get .r9 = addr (bits a.preset - k)) :
    ∃ t, Ready e a t 152 ∧
      Segment e s t (eventsLog e a (scan a j n k)) (eventsData e a (scan a j n k)) ∧
      Progress m a t.mem.read (pos a j (bits a.preset)) ∧
      t.regs.get .rdi = addr (seat a (pos a j (bits a.preset))) ∧
      t.regs.get .rsi = addr (maskAddr a j) ∧
      t.regs.get .rdx = addr (cell a (selected a (pos a j (bits a.preset))).length) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (groups a.preset - j) := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst k
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact ⟨s,h,⟨.nil _,(by intro x hx;cases hx),rfl,(by intro x hx;cases hx)⟩,read,grdi,grsi,grdx,grcx,gr10⟩
  | succ n ih =>
    have hk : k < bits a.preset := by omega
    rw [ite_eq_left hk] at h
    obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r10,v1_r8,v1_r9⟩ := runTest ha he hj hk h grdi grsi grdx grcx gr10 gr8 gr9
    have read1 : Progress m a s1.mem.read (pos a j k) := by rw [b1];exact read
    rw [scan]
    by_cases no : chosen a (pos a j k) ≠ true
    · rw [ite_eq_left no] at h1 ⊢
      have prog : Progress m a s1.mem.read (pos a j k+1) := read1.skip no
      have ptr : s1.regs.get .rdx = addr (cell a (selected a (pos a j k+1)).length) := by
        rw [oneMore,ite_eq_right no,List.append_nil]
        exact v1_rdx
      obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r10,v3_r8,v3_r9⟩ := runNext ha he hj hk h1 v1_rdi v1_rsi ptr v1_rcx v1_r10 v1_r8 v1_r9
      have read3 : Progress m a s3.mem.read (pos a j (k+1)) := by rw [b3];exact prog
      obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r10⟩ := ih (by omega) read3 h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r10 v3_r8 v3_r9
      exact ⟨s4,h4,p1.join (p3.join (p4)),b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r10⟩
    rw [ite_eq_right no] at h1 ⊢
    have yes := Classical.byContradiction no
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rdx,v2_rcx,v2_r10,v2_r8,v2_r9⟩ := runAppend ha he read1.frame en hit hj hk yes h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r10 v1_r8 v1_r9
    have prog : Progress m a s2.mem.read (pos a j k+1) := read1.push he en hit (posLt hj hk) yes b2
    have ptr : s2.regs.get .rdx = addr (cell a (selected a (pos a j k+1)).length) := by
      rw [oneMore,ite_eq_left yes,List.length_append,List.length_singleton]
      exact v2_rdx
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rdx,v3_rcx,v3_r10,v3_r8,v3_r9⟩ := runNext ha he hj hk h2 v2_rdi v2_rsi ptr v2_rcx v2_r10 v2_r8 v2_r9
    have read3 : Progress m a s3.mem.read (pos a j (k+1)) := by rw [b3];exact prog
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r10⟩ := ih (by omega) read3 h3 v3_rdi v3_rsi v3_rdx v3_rcx v3_r10 v3_r8 v3_r9
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r10⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
