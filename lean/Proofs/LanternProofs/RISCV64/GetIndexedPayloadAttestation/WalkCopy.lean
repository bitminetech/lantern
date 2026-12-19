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

theorem walkCopy (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (fuel : idx+n = 6)
    (read : Copied m a s.mem (3 * idx))
    (h : Ready e a.preset (if idx < 6 then 188 else 228) u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.out+168))
    (g11 : s.reg 11 = addr (payloadAddr a (3 * idx)))
    (g12 : s.reg 12 = addr (dest a (3 * idx)))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (6 - idx)) :
    ∃ v t, Ready e a.preset 228 v t ∧
      Segment e u s v t (eventsLog e a (moveWords n idx)) ∧
      Copied m a t.mem (3*6) ∧
      Held e t ∧
      t.reg 10 = addr (a.out+168) ∧
      t.reg 11 = addr (payloadAddr a (3*6)) ∧
      t.reg 12 = addr (dest a (3*6)) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (6-6) := by
  induction n generalizing u s idx with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst idx
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact ⟨u,s,h,⟨fun _ _ _ w => w,SystemRegistersAgree.refl _⟩,read,keep,g10,g11,g12,g13,g16⟩
  | succ n ih =>
    have hi : idx < 6 := by omega
    rw [ite_eq_left hi] at h
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_16,v1_15,v1_17⟩ := runFirst ha he read.frame en hit hi h keep g10 g11 g12 g13 g16
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13,v2_16,v2_17⟩ := runSecond ha he en hit hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_16 v1_15 v1_17
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13,v3_16⟩ := runThird ha he en hit hi h2 k2 v2_10 v2_11 v2_12 v2_13 v2_16 v2_17
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_16⟩ := runRotate ha he hi h3 k3 v3_10 v3_11 v3_12 v3_13 v3_16
    have r1 := read.push he en hit (by omega) b1
    have r2 := r1.push he en hit (by omega) b2
    have r3 := r2.push he en hit (by omega) b3
    have read4 : Copied m a s4.mem (3*(idx+1)) := by
      rw [b4,show 3*(idx+1) = 3 * idx+2+1 by omega]
      exact r3
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_11,v5_12,v5_13,v5_16⟩ := ih (by omega) read4 h4 k4 v4_10 v4_11 v4_12 v4_13 v4_16
    rw [moveWords]
    exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,k5,v5_10,v5_11,v5_12,v5_13,v5_16⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
