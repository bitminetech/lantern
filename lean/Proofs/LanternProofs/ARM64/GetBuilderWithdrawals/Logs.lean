import LanternProofs.ARM64.GetBuilderWithdrawals.Gate
import LanternProofs.ARM64.GetBuilderWithdrawals.Queue
import LanternProofs.ARM64.GetBuilderWithdrawals.Trim
import LanternProofs.ARM64.GetBuilderWithdrawals.Check
import LanternProofs.ARM64.GetBuilderWithdrawals.Start
import LanternProofs.ARM64.GetBuilderWithdrawals.Test
import LanternProofs.ARM64.GetBuilderWithdrawals.Pair
import LanternProofs.ARM64.GetBuilderWithdrawals.Bytes
import LanternProofs.ARM64.GetBuilderWithdrawals.Next
import LanternProofs.ARM64.GetBuilderWithdrawals.Done
import LanternProofs.ARM64.GetBuilderWithdrawals.Invalid
import LanternProofs.ARM64.GetBuilderWithdrawals.Overflow
import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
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

def returnAt (a : Args) :=
  if limit a < a.used then 48
  else if room a < count a then 50
  else 46

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _, 0 => testLog e a ++ doneLog e a
  | idx, n+1 => testLog e a ++ (pairLog e a idx ++ (bytesLog e a idx ++
      (nextLog e a ++ loopLog e a (idx+1) n)))

def checkedLog (e : Env) (a : Args) :=
  checkLog e a ++ (if room a < count a then overflowLog e a
    else startLog e a ++ loopLog e a 0 (count a))

def selectedLog (e : Env) (a : Args) :=
  queueLog e a ++ (if space a < a.queued then checkedLog e a
    else trimLog e a ++ checkedLog e a)

def routeLog (e : Env) (a : Args) :=
  gateLog e a ++ (if limit a < a.used then invalidLog e a else selectedLog e a)

theorem loopBound (e : Env) (a : Args) (idx n : Nat) :
    (loopLog e a idx n).length ≤ 4 + 20*n := by
  induction n generalizing idx with
  | zero => rw [loopLog];simp [testLog,doneLog]
  | succ n ih =>
    have := ih (idx+1)
    rw [loopLog]
    simp only [testLog,pairLog,bytesLog,nextLog,List.length_append,List.length_cons,List.length_nil]
    omega

theorem routeBound (e : Env) (a : Args) : (routeLog e a).length + 1 ≤ 40+20*count a := by
  have := loopBound e a 0 (count a)
  unfold routeLog selectedLog checkedLog
  (repeat' split) <;>
    simp only [gateLog,invalidLog,queueLog,trimLog,checkLog,overflowLog,startLog,
      List.length_append,List.length_cons,List.length_nil] <;> omega

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
