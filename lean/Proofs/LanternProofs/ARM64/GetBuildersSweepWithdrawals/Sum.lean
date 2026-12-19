import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Scans

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}

variable {res : Option UInt64} {xs : List Withdrawal}

theorem sumAll (ha : admitted e m a) (he : Entry m a)
    (total : Total m a idx ws res path)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 37 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (0))
    (g3 : get s 3 = addr (a.prior))
    (g6 : get s 6 = addr (a.used)) :
    ∃ t, Ready e (if res.isSome then 61 else 148) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Published m a t.mem.read8 ws next k ∧
      (∀ v0, res = some v0 →
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (v0.toNat)) := by
  have len : (prior m a).toList.length = a.used := by rw [Array.length_toList,priorSize]
  have count : (prior m a).toList.length < 2^64 := by rw [len];exact he.usedLt
  rw [← len] at g6
  cases total with
  | failed first =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := scanP ha he first rfl count pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    exact ⟨s1,h1,p1,b1,by simp⟩
  | both first second =>
    obtain ⟨s1,h1,p1,b1,regs⟩ := scanP ha he first rfl count pub small h g0 g2 g4 g11 g9 g10 g12 g13 g5 g7 g1 g3 g6
    obtain ⟨v1_0,v1_2,v1_4,v1_11,v1_9,v1_10,v1_12,v1_13,v1_5,v1_7,v1_1⟩ := regs _ rfl
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_4,v2_11,v2_9,v2_10,v2_12,v2_13,v2_5,v2_7,v2_1,v2_3,v2_6⟩ := runSwitch ha he b1 small h1 v1_0 v1_2 v1_4 v1_11 v1_9 v1_10 v1_12 v1_13 v1_5 v1_7 v1_1
    have pub2 : Published m a s2.mem.read8 ws next k := by rw [b2];exact b1
    have size : ws.toList.length < 2^64 := by rw [Array.length_toList];exact pub.count.1
    rw [← Array.length_toList] at v2_6
    obtain ⟨s3,h3,p3,b3,final⟩ := scanW ha he second rfl size pub2 small h2 v2_0 v2_2 v2_4 v2_11 v2_9 v2_10 v2_12 v2_13 v2_5 v2_7 v2_1 v2_3 v2_6
    exact ⟨s3,h3,(by rw [appLog];exact p1.join (p2.join p3)),b3,final⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
