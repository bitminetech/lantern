import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Issue

noncomputable section
namespace Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetPendingPartialWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}

variable {res : Option UInt64} {xs : List Withdrawal}

variable {choice : Choice} {amount : UInt64}

theorem clipPath (ha : admitted e m a) (he : Entry m a)
    (hq : k < a.queued) (more : 32000000000 < amount.toNat)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 320 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (a.queued))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (pending a k))
    (g17 : s.reg 17 = addr (idx))
    (g11 : s.reg 11 = addr (amount.toNat))
    (g13 : s.reg 13 = addr (source a idx))
    (g16 : s.reg 16 = addr (32000000000)) :
    ∃ v t, Ready e a.mode 336 v t ∧
      Segment e u s v t (eventsLog e a (transferPath m a k amount)) ∧
      Published m a t.mem ws next k ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.validators) ∧
      t.reg 29 = addr (a.queued) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (pending a k) ∧
      t.reg 17 = addr (idx) ∧
      t.reg 11 = addr ((take m a k amount).toNat) ∧
      t.reg 13 = addr (source a idx) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13,v1_5⟩ := runReduce (amount:=amount) ha he pub small hq more h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16
  have pub1 : Published m a s1.mem ws next k := by rw [b1];exact pub
  have rq : (UInt64.ofNat (requested m a k)).toNat = requested m a k :=
    UInt64.toNat_ofNat_of_lt' (GetIndexForNewBuilder.u64At_lt _ _)
  unfold transferPath take
  by_cases fit : (amount-32000000000).toNat ≤ requested m a k
  · rw [ite_eq_left fit] at h1
    rw [ite_eq_left fit,UInt64.min_def,ite_eq_left (by rw [UInt64.le_iff_toNat_le,rq];exact fit)]
    exact ⟨u1,s1,h1,p1,pub1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_17,v1_11,v1_13⟩
  · rw [ite_eq_right fit] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13⟩ := runClip (amount:=amount-32000000000) ha he pub1 small h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_17 v1_11 v1_13 v1_5
    have pub2 : Published m a s2.mem ws next k := by rw [b2];exact pub1
    rw [ite_eq_right fit,UInt64.min_def,ite_eq_right (by rw [UInt64.le_iff_toNat_le,rq];omega),rq]
    exact ⟨u2,s2,h2,p1.join (p2),pub2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_17,v2_11,v2_13⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
