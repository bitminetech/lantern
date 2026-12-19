import LanternProofs.ARM64.AddBuilderToRegistry.Init
import LanternProofs.ARM64.AddBuilderToRegistry.Test
import LanternProofs.ARM64.AddBuilderToRegistry.Due
import LanternProofs.ARM64.AddBuilderToRegistry.Balance
import LanternProofs.ARM64.AddBuilderToRegistry.Next
import LanternProofs.ARM64.AddBuilderToRegistry.Room
import LanternProofs.ARM64.AddBuilderToRegistry.Extend
import LanternProofs.ARM64.AddBuilderToRegistry.Fail
import LanternProofs.ARM64.AddBuilderToRegistry.Part0
import LanternProofs.ARM64.AddBuilderToRegistry.Part1
import LanternProofs.ARM64.AddBuilderToRegistry.Part2
import LanternProofs.ARM64.AddBuilderToRegistry.Part3
import LanternProofs.ARM64.AddBuilderToRegistry.Part4
import LanternProofs.ARM64.AddBuilderToRegistry.Part5
import LanternProofs.ARM64.AddBuilderToRegistry.Part6
import LanternProofs.ARM64.AddBuilderToRegistry.Part7
import LanternProofs.ARM64.AddBuilderToRegistry.Part8
import LanternProofs.ARM64.AddBuilderToRegistry.Part9
import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.AddBuilderToRegistry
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

def returnAt (m : Reference.Memory) (a : Args) := if enough m a then 91 else 93

def writeLog (e : Env) (m : Reference.Memory) (a : Args) :=
  log0 e m a ++
    log1 e m a ++
    log2 e m a ++
    log3 e m a ++
    log4 e m a ++
    log5 e m a ++
    log6 e m a ++
    log7 e m a ++
    log8 e m a ++
    log9 e m a

def scanLog (e : Env) (m : Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => testLog e a ++ (roomLog e a ++
      (if enough m a then extendLog e a ++ writeLog e m a else failLog e a))
  | idx, n+1 =>
    let skip := nextLog e a ++ scanLog e m a (idx+1) n
    testLog e a ++ (dueLog e a idx ++
      (if now m a < due m a idx then skip
       else balanceLog e a idx ++ (if funds m a idx = 0 then writeLog e m a else skip)))

def routeLog (e : Env) (m : Reference.Memory) (a : Args) :=
  initLog e a ++ scanLog e m a 0 a.count

theorem limit (e : Env) (m : Reference.Memory) (a : Args) (idx n : Nat) :
    (scanLog e m a idx n).length ≤ 100 + 12*n := by
  have wr : (writeLog e m a).length ≤ 70 := by
    simp only [writeLog,List.length_append,log0,log1,log2,log3,log4,log5,log6,log7,log8,log9,List.length_cons,List.length_nil]
    decide
  induction n generalizing idx with
  | zero =>
    rw [scanLog]
    split <;> simp only [testLog,roomLog,extendLog,failLog,List.length_append,List.length_cons,List.length_nil] <;> omega
  | succ n ih =>
    have := ih (idx+1)
    rw [scanLog]
    (repeat' split) <;>
      simp only [testLog,dueLog,balanceLog,nextLog,List.length_append,List.length_cons,List.length_nil] <;> omega

end Lantern.Proofs.ARM64.AddBuilderToRegistry
