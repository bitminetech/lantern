import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Logs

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

theorem appendRow (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators) (space : ws.size < limit a)
    (succ : next.toNat+1 < 2^64) {amount : UInt64}
    (pub : Published m a s.mem ws next k)
    (h : Ready e a.mode 368 u s)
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
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (amount.toNat))
    (g13 : s.reg 13 = addr (source a idx))
    (g16 : s.reg 16 = addr (dest a ws.size))
    (g5 : s.reg 5 = addr (next.toNat+1)) :
    ∃ v t, Ready e a.mode 568 v t ∧
      Segment e u s v t (eventsLog e a (stores idx ws.size)) ∧
      Published m a t.mem (ws.push (pay m a idx next amount)) (next+1) k ∧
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
      t.reg 15 = addr (pending a k) := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_12,v1_14,v1_28,v1_31,v1_6,v1_7,v1_29,v1_30,v1_15,v1_13,v1_16⟩ := runPay ha he space succ h keep g10 g12 g14 g28 g31 g6 g7 g29 g30 g15 g17 g11 g13 g16 g5
  have rd1 := started b1 (frame pub (Nat.le_of_lt space)) space
  obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_12,v2_14,v2_28,v2_31,v2_6,v2_7,v2_29,v2_30,v2_15,v2_13,v2_16⟩ := runAddress0 ha he space hi rd1 h1 k1 v1_10 v1_12 v1_14 v1_28 v1_31 v1_6 v1_7 v1_29 v1_30 v1_15 v1_13 v1_16
  have rd2 := rd1.step (destSpan he space (off:=56) (n:=8) (by decide) (by decide)) b2
  obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_12,v3_14,v3_28,v3_31,v3_6,v3_7,v3_29,v3_30,v3_15,v3_13,v3_16⟩ := runAddress1 ha he space hi rd2 h2 k2 v2_10 v2_12 v2_14 v2_28 v2_31 v2_6 v2_7 v2_29 v2_30 v2_15 v2_13 v2_16
  have rd3 := rd2.step (destSpan he space (off:=64) (n:=8) (by decide) (by decide)) b3
  obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_12,v4_14,v4_28,v4_31,v4_6,v4_7,v4_29,v4_30,v4_15⟩ := runAddress2 ha he space hi rd3 h3 k3 v3_10 v3_12 v3_14 v3_28 v3_31 v3_6 v3_7 v3_29 v3_30 v3_15 v3_13 v3_16
  have written := finishWords he space b1 b2 b3 b4
  obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_12,v5_14,v5_28,v5_31,v5_6,v5_7,v5_29,v5_30,v5_15⟩ := runBump ha he space (countBefore he pub written) h4 k4 v4_10 v4_12 v4_14 v4_28 v4_31 v4_6 v4_7 v4_29 v4_30 v4_15
  exact ⟨u5,s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),complete he pub space succ written b5,k5,v5_10,v5_12,v5_14,v5_28,v5_31,v5_6,v5_7,v5_29,v5_30,v5_15⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
