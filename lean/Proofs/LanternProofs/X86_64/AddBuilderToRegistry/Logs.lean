import LanternProofs.X86_64.AddBuilderToRegistry.Init
import LanternProofs.X86_64.AddBuilderToRegistry.Test
import LanternProofs.X86_64.AddBuilderToRegistry.Due
import LanternProofs.X86_64.AddBuilderToRegistry.Balance
import LanternProofs.X86_64.AddBuilderToRegistry.Next
import LanternProofs.X86_64.AddBuilderToRegistry.Room
import LanternProofs.X86_64.AddBuilderToRegistry.Extend
import LanternProofs.X86_64.AddBuilderToRegistry.Fail
import LanternProofs.X86_64.AddBuilderToRegistry.Part0
import LanternProofs.X86_64.AddBuilderToRegistry.Part1
import LanternProofs.X86_64.AddBuilderToRegistry.Part2
import LanternProofs.X86_64.AddBuilderToRegistry.Part3
import LanternProofs.X86_64.AddBuilderToRegistry.Part4
import LanternProofs.X86_64.AddBuilderToRegistry.Part5
import LanternProofs.X86_64.AddBuilderToRegistry.Part6
import LanternProofs.X86_64.AddBuilderToRegistry.Part7
import LanternProofs.X86_64.AddBuilderToRegistry.Part8
import LanternProofs.X86_64.AddBuilderToRegistry.Part9
import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def returnAt (m : Reference.Memory) (a : Args) := if enough m a then 363 else 369

def writeLog (e : Env) (_m : Reference.Memory) (a : Args) :=
  log0 e a ++
    log1 e a ++
    log2 e a ++
    log3 e a ++
    log4 e a ++
    log5 e a ++
    log6 e a ++
    log7 e a ++
    log8 e a ++
    log9 e a

def scanLog (e : Env) (m : Reference.Memory) (a : Args) : Nat → Nat → Log
  | _, 0 => testLog e a ++ (roomLog e a ++
      (if enough m a then extendLog e a ++ writeLog e m a else failLog e a))
  | idx, n+1 =>
    let skip := nextLog e a ++ scanLog e m a (idx+1) n
    testLog e a ++ (dueLog e a idx ++
      (if now m a < due m a idx then skip
       else balanceLog e a idx ++ (if funds m a idx = 0 then writeLog e m a else skip)))

def routeLog (e : Env) (m : Reference.Memory) (a : Args) :=
  initLog e a ++ scanLog e m a 0 a.count

def writeData (e : Env) (m : Reference.Memory) (a : Args) :=
  data0 e m a ++
    data1 e m a ++
    data2 e m a ++
    data3 e m a ++
    data4 e m a ++
    data5 e m a ++
    data6 e m a ++
    data7 e m a ++
    data8 e m a ++
    data9 e m a

def scanData (e : Env) (m : Reference.Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => testData e a ++ (roomData e a ++
      (if enough m a then extendData e a ++ writeData e m a else failData e a))
  | idx, n+1 =>
    let skip := nextData e a ++ scanData e m a (idx+1) n
    testData e a ++ (dueData e a idx ++
      (if now m a < due m a idx then skip
       else balanceData e a idx ++ (if funds m a idx = 0 then writeData e m a else skip)))

def routeData (e : Env) (m : Reference.Memory) (a : Args) :=
  initData e a ++ scanData e m a 0 a.count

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

end Lantern.Proofs.X86_64.AddBuilderToRegistry
