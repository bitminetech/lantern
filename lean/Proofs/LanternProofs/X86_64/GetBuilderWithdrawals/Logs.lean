import LanternProofs.X86_64.GetBuilderWithdrawals.Gate
import LanternProofs.X86_64.GetBuilderWithdrawals.Queue
import LanternProofs.X86_64.GetBuilderWithdrawals.Trim
import LanternProofs.X86_64.GetBuilderWithdrawals.Check
import LanternProofs.X86_64.GetBuilderWithdrawals.Start
import LanternProofs.X86_64.GetBuilderWithdrawals.Test
import LanternProofs.X86_64.GetBuilderWithdrawals.Pair
import LanternProofs.X86_64.GetBuilderWithdrawals.Bytes
import LanternProofs.X86_64.GetBuilderWithdrawals.Next
import LanternProofs.X86_64.GetBuilderWithdrawals.Done
import LanternProofs.X86_64.GetBuilderWithdrawals.Invalid
import LanternProofs.X86_64.GetBuilderWithdrawals.Overflow
import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def returnAt (a : Args) :=
  if limit a < a.used then 190
  else if room a < count a then 196
  else 184

def loopLog (e : Env) (a : Args) : Nat → Nat → Log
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

def loopData (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => testData e a ++ doneData e a
  | idx, n+1 => testData e a ++ (pairData e a idx ++ (bytesData e a idx ++
      (nextData e a ++ loopData e a (idx+1) n)))

def checkedData (e : Env) (a : Args) :=
  checkData e a ++ (if room a < count a then overflowData e a
    else startData e a ++ loopData e a 0 (count a))

def selectedData (e : Env) (a : Args) :=
  queueData e a ++ (if space a < a.queued then checkedData e a
    else trimData e a ++ checkedData e a)

def routeData (e : Env) (a : Args) :=
  gateData e a ++ (if limit a < a.used then invalidData e a else selectedData e a)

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

end Lantern.Proofs.X86_64.GetBuilderWithdrawals
