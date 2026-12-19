import LanternProofs.RISCV64.AddBuilderToRegistry.Init
import LanternProofs.RISCV64.AddBuilderToRegistry.Test
import LanternProofs.RISCV64.AddBuilderToRegistry.Due
import LanternProofs.RISCV64.AddBuilderToRegistry.Balance
import LanternProofs.RISCV64.AddBuilderToRegistry.Next
import LanternProofs.RISCV64.AddBuilderToRegistry.Room
import LanternProofs.RISCV64.AddBuilderToRegistry.Extend
import LanternProofs.RISCV64.AddBuilderToRegistry.Fail
import LanternProofs.RISCV64.AddBuilderToRegistry.Part0
import LanternProofs.RISCV64.AddBuilderToRegistry.Part1
import LanternProofs.RISCV64.AddBuilderToRegistry.Part2
import LanternProofs.RISCV64.AddBuilderToRegistry.Part3
import LanternProofs.RISCV64.AddBuilderToRegistry.Part4
import LanternProofs.RISCV64.AddBuilderToRegistry.Part5
import LanternProofs.RISCV64.AddBuilderToRegistry.Part6
import LanternProofs.RISCV64.AddBuilderToRegistry.Part7
import LanternProofs.RISCV64.AddBuilderToRegistry.Part8
import LanternProofs.RISCV64.AddBuilderToRegistry.Part9
import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def returnAt (m : Reference.Memory) (a : Args) := if enough m a then 360 else 368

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

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
