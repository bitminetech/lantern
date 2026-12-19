import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

variable {path : Tape}

theorem rotateAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (rot : Rotating m a s.mem idx) (fuel : idx+n = 7*slots a)
    (h : Ready e a.preset (if idx < 7*slots a then 300 else 328) u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (pay a idx))
    (g11 : s.reg 11 = addr (pay a (7*slots a + idx)))
    (g12 : s.reg 12 = addr (7*slots a - idx))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset 336 v t ∧
      Segment e u s v t (eventsLog e a (rotation n idx)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  induction n generalizing idx u s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10⟩ := runDone ha he h keep g13
    have eq : idx = 7*slots a := by omega
    rw [eq] at rot
    obtain ⟨fr,res⟩ := finish he en ok rot b1
    exact ⟨u1,s1,h1,p1,fr,k1,by rw [v1_10];exact res⟩
  | succ n ih =>
    have hi : idx < 7*slots a := by omega
    rw [ite_eq_left hi] at h
    obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_5⟩ := runRead ha he (rot.read hi) hi h keep g10 g11 g12 g13
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_12,v2_13⟩ := runWrite ha he hi h1 k1 v1_10 v1_11 v1_12 v1_13 v1_5
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_12,v3_13⟩ := runClear ha he hi h2 k2 v2_10 v2_11 v2_12 v2_13
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13⟩ := runRotate ha he hi h3 k3 v3_10 v3_11 v3_12 v3_13
    rw [b1] at b2
    have nx := rot.push he en hi b2 b3
    rw [← b4] at nx
    obtain ⟨u5,s5,h5,p5,b5,k5,res⟩ := ih nx (by omega) h4 k4 v4_10 v4_11 v4_12 v4_13
    exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,k5,res⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
