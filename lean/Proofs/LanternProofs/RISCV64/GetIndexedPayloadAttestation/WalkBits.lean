import LanternProofs.PayloadIndexSchedule
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

theorem walkBits (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (hj : j < groups a.preset) (fuel : k+n = bits a.preset)
    (read : Progress m a s.mem (pos a j k))
    (h : Ready e a.preset (if k < bits a.preset then 108 else 144) u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (seat a (pos a j k)))
    (g11 : s.reg 11 = addr (maskAddr a j))
    (g12 : s.reg 12 = addr (cell a (selected a (pos a j k)).length))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (groups a.preset - j))
    (g14 : s.reg 14 = addr (mask a j k))
    (g15 : s.reg 15 = addr (bits a.preset - k)) :
    ∃ v t, Ready e a.preset 144 v t ∧
      Segment e u s v t (eventsLog e a (scan a j n k)) ∧
      Progress m a t.mem (pos a j (bits a.preset)) ∧
      Held e t ∧
      t.reg 10 = addr (seat a (pos a j (bits a.preset))) ∧
      t.reg 11 = addr (maskAddr a j) ∧
      t.reg 12 = addr (cell a (selected a (pos a j (bits a.preset))).length) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (groups a.preset - j) := by
  induction n generalizing u s k with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst k
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact ⟨u,s,h,⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,read,keep,g10,g11,g12,g13,g16⟩
  | succ n ih =>
    have hk : k < bits a.preset := by omega
    rw [ite_eq_left hk] at h
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_16,v1_14,v1_15⟩ := runTest ha he hj hk h keep g10 g11 g12 g13 g16 g14 g15
    have read1 : Progress m a s1.mem (pos a j k) := by rw [b1];exact read
    rw [scan]
    by_cases no : chosen a (pos a j k) ≠ true
    · rw [ite_eq_left no] at h1 ⊢
      have prog : Progress m a s1.mem (pos a j k+1) := read1.skip no
      have ptr : s1.reg 12 = addr (cell a (selected a (pos a j k+1)).length) := by
        rw [oneMore,ite_eq_right no,List.append_nil]
        exact v1_12
      obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_16,v3_14,v3_15⟩ := runNext ha he hj hk h1 k1 v1_10 v1_11 ptr v1_13 v1_16 v1_14 v1_15
      have read3 : Progress m a s3.mem (pos a j (k+1)) := by rw [b3];exact prog
      obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_16⟩ := ih (by omega) read3 h3 k3 v3_10 v3_11 v3_12 v3_13 v3_16 v3_14 v3_15
      exact ⟨u4,s4,h4,p1.join (p3.join (p4)),b4,k4,v4_10,v4_11,v4_12,v4_13,v4_16⟩
    rw [ite_eq_right no] at h1 ⊢
    have yes := Classical.byContradiction no
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_16,v2_14,v2_15⟩ := runAppend ha he read1.frame en hit hj hk yes h1 k1 v1_10 v1_11 v1_12 v1_13 v1_16 v1_14 v1_15
    have prog : Progress m a s2.mem (pos a j k+1) := read1.push he en hit (posLt hj hk) yes b2
    have ptr : s2.reg 12 = addr (cell a (selected a (pos a j k+1)).length) := by
      rw [oneMore,ite_eq_left yes,List.length_append,List.length_singleton]
      exact v2_12
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_16,v3_14,v3_15⟩ := runNext ha he hj hk h2 k2 v2_10 v2_11 ptr v2_13 v2_16 v2_14 v2_15
    have read3 : Progress m a s3.mem (pos a j (k+1)) := by rw [b3];exact prog
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_16⟩ := ih (by omega) read3 h3 k3 v3_10 v3_11 v3_12 v3_13 v3_16 v3_14 v3_15
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,v4_10,v4_11,v4_12,v4_13,v4_16⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
