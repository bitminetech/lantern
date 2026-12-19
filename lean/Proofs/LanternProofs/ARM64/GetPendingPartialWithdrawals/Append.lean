import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.Logs

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.GetPendingPartialWithdrawals
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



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
    (pub : Published m a s.mem.read8 ws next k)
    (h : Ready e 106 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx))
    (g6 : get s 6 = addr (dest a ws.size))
    (g8 : get s 8 = addr (next.toNat)) :
    ∃ t, Ready e 155 t ∧
      Segment e s t (eventsLog e a (stores idx ws.size)) ∧
      Published m a t.mem.read8 (ws.push (pay m a idx next amount)) (next+1) k ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_3,v1_6⟩ := runPay ha he space succ h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6 g8
  have rd1 := started b1 (frame pub (Nat.le_of_lt space)) space
  obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_3,v2_6⟩ := runAddress0 ha he space hi rd1 h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_3 v1_6
  have rd2 := rd1.step (destSpan he space (off:=56) (n:=8) (by decide) (by decide)) b2
  obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_4,v3_11,v3_9,v3_10,v3_12,v3_13,v3_5,v3_3,v3_6⟩ := runAddress1 ha he space hi rd2 h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_3 v2_6
  have rd3 := rd2.step (destSpan he space (off:=64) (n:=8) (by decide) (by decide)) b3
  obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_4,v4_11,v4_9,v4_10,v4_12,v4_13,v4_5⟩ := runAddress2 ha he space hi rd3 h3 v3_0 v3_2 v3_4 v3_11 v3_9 v3_10 v3_12 v3_13 v3_5 v3_3 v3_6
  have written := finishWords he space b1 b2 b3 b4
  obtain ⟨s5,h5,p5,b5,v5_0,v5_2,v5_4,v5_11,v5_9,v5_10,v5_12,v5_13,v5_5⟩ := runBump ha he space (countBefore he pub written) h4 v4_0 v4_2 v4_4 v4_11 v4_9 v4_10 v4_12 v4_13 v4_5
  exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),complete he pub space succ written b5,v5_0,v5_2,v5_4,v5_11,v5_9,v5_10,v5_12,v5_13,v5_5⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
