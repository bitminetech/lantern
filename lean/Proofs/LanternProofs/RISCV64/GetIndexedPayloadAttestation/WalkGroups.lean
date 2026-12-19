import LanternProofs.PayloadIndexSchedule
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.WalkBits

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

theorem walkGroups (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (fuel : j+n = groups a.preset)
    (read : Progress m a s.mem (pos a j 0))
    (h : Ready e a.preset (if j < groups a.preset then 100 else 156) u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (seat a (pos a j 0)))
    (g11 : s.reg 11 = addr (maskAddr a j))
    (g12 : s.reg 12 = addr (cell a (selected a (pos a j 0)).length))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (groups a.preset - j)) :
    ∃ v t, Ready e a.preset 156 v t ∧
      Segment e u s v t (eventsLog e a (collect a n j)) ∧
      Progress m a t.mem (pos a (groups a.preset) 0) ∧
      Held e t ∧
      t.reg 10 = addr (seat a (pos a (groups a.preset) 0)) ∧
      t.reg 11 = addr (maskAddr a (groups a.preset)) ∧
      t.reg 12 = addr (cell a (selected a (pos a (groups a.preset) 0)).length) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (groups a.preset-(groups a.preset)) := by
  induction n generalizing u s j with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst j
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact ⟨u,s,h,⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,read,keep,g10,g11,g12,g13,g16⟩
  | succ n ih =>
    have hj : j < groups a.preset := by omega
    rw [ite_eq_left hj] at h
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_16,v1_14,v1_15⟩ := runLoad ha he read.frame hj h keep g10 g11 g12 g13 g16
    have read1 : Progress m a s1.mem (pos a j 0) := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_16⟩ := walkBits ha he en hit hj (k:=0) (n:=bits a.preset) (by omega) read1 (by rw [ite_eq_left (sizes a).2.2.1];exact h1) k1 v1_10 v1_11 v1_12 v1_13 v1_16 (by rw [mask,Nat.shiftRight_zero];exact v1_14) v1_15
    rw [posEnd] at b2 v2_10 v2_12
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_16⟩ := runBump ha he hj h2 k2 v2_10 v2_11 v2_12 v2_13 v2_16
    have read3 : Progress m a s3.mem (pos a (j+1) 0) := by rw [b3];exact b2
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_16⟩ := ih (by omega) read3 h3 k3 v3_10 v3_11 v3_12 v3_13 v3_16
    rw [collect,appLog,appLog]
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,v4_10,v4_11,v4_12,v4_13,v4_16⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
