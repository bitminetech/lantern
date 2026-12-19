import LanternProofs.RISCV64.GetBuilderWithdrawals.Gate
import LanternProofs.RISCV64.GetBuilderWithdrawals.Queue
import LanternProofs.RISCV64.GetBuilderWithdrawals.Trim
import LanternProofs.RISCV64.GetBuilderWithdrawals.Check
import LanternProofs.RISCV64.GetBuilderWithdrawals.Start
import LanternProofs.RISCV64.GetBuilderWithdrawals.Test
import LanternProofs.RISCV64.GetBuilderWithdrawals.Pair
import LanternProofs.RISCV64.GetBuilderWithdrawals.Bytes
import LanternProofs.RISCV64.GetBuilderWithdrawals.Next
import LanternProofs.RISCV64.GetBuilderWithdrawals.Done
import LanternProofs.RISCV64.GetBuilderWithdrawals.Invalid
import LanternProofs.RISCV64.GetBuilderWithdrawals.Overflow
import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def returnAt (a : Args) :=
  if limit a < a.used then 188
  else if room a < count a then 196
  else 180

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

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
