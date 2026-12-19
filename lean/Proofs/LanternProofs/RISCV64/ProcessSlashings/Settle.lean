import LanternProofs.SlashingPenaltySchedule
import LanternProofs.RISCV64.ProcessSlashings.Groups

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}

variable {path : Tape}

theorem settleAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (orig : s.mem = m)
    (h : Ready e a.mode 100 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (total a)) :
    ∃ v t, Ready e a.mode (returnAt (scaledEnd a)) v t ∧
      Segment e u s v t (eventsLog e a (settle a)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_13,v1_7,v1_17,v1_5⟩ := runFloor ha he ok h keep g10 g13 g7 g17
  unfold settle
  by_cases c1 : 1000000000 ≤ total a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_13,v2_7,v2_17,v2_14,v2_11,v2_5⟩ := runSetup ha he h1 k1 v1_10 v1_13 v1_7 (by rw [stake,Nat.max_eq_right c1];exact v1_17)
    have o2 : s2.mem = m := by rw [b2,b1,orig]
    have ht : Ready e a.mode (if 0 < window a.preset then 140 else 168) u2 s2 := by rw [ite_eq_left (by have := bounds he;omega)];exact h2
    obtain ⟨u3,s3,h3,p3,b3,k3,res⟩ := groupAll ha he en ok (grouped a) (acc:=0) (by decide) (by rw [Nat.zero_add,show 4*(window a.preset / 4) = window a.preset by have := grouped a;omega];rfl) o2 ht k2 v2_10 v2_13 v2_7 v2_17 v2_14 v2_11 v2_5
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),b3,k3,res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_13,v2_7,v2_17⟩ := runRaise ha he h1 k1 v1_10 v1_13 v1_7 v1_5
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_13,v3_7,v3_17,v3_14,v3_11,v3_5⟩ := runSetup ha he h2 k2 v2_10 v2_13 v2_7 (by rw [stake,Nat.max_eq_left (by omega)];exact v2_17)
  have o3 : s3.mem = m := by rw [b3,b2,b1,orig]
  have ht : Ready e a.mode (if 0 < window a.preset then 140 else 168) u3 s3 := by rw [ite_eq_left (by have := bounds he;omega)];exact h3
  obtain ⟨u4,s4,h4,p4,b4,k4,res⟩ := groupAll ha he en ok (grouped a) (acc:=0) (by decide) (by rw [Nat.zero_add,show 4*(window a.preset / 4) = window a.preset by have := grouped a;omega];rfl) o3 ht k3 v3_10 v3_13 v3_7 v3_17 v3_14 v3_11 v3_5
  exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),b4,k4,res⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
