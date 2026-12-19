import LanternProofs.ProcessBuilderExitRequest.Stored
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Init
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Search
import LanternProofs.RISCV64.ProcessBuilderExitRequest.BeginKey
import LanternProofs.RISCV64.ProcessBuilderExitRequest.KeyAt
import LanternProofs.RISCV64.ProcessBuilderExitRequest.KeyNext
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Hit
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Advance
import LanternProofs.RISCV64.ProcessBuilderExitRequest.CheckDeposit
import LanternProofs.RISCV64.ProcessBuilderExitRequest.CheckExit
import LanternProofs.RISCV64.ProcessBuilderExitRequest.BeginAddress
import LanternProofs.RISCV64.ProcessBuilderExitRequest.AddressAt
import LanternProofs.RISCV64.ProcessBuilderExitRequest.AddressNext
import LanternProofs.RISCV64.ProcessBuilderExitRequest.BeginQueue
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Queue
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Owner
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Credit
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Bump
import LanternProofs.RISCV64.ProcessBuilderExitRequest.BeginPay
import LanternProofs.RISCV64.ProcessBuilderExitRequest.PayOwner
import LanternProofs.RISCV64.ProcessBuilderExitRequest.PayCredit
import LanternProofs.RISCV64.ProcessBuilderExitRequest.PayBump
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Balance
import LanternProofs.RISCV64.ProcessBuilderExitRequest.EpochAt
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Write
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Valid
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Invalid
noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


variable {path : Tape} {pos acc : Nat}

def blockLog (e : Env) (a : Args) : Block → List Event
  | .init => initLog e a
  | .search idx => searchLog e a idx
  | .beginKey idx => beginkeyLog e a idx
  | .keyAt idx k => keyatLog e a idx k
  | .keyNext idx k => keynextLog e a idx k
  | .hit idx => hitLog e a idx
  | .advance idx => advanceLog e a idx
  | .checkDeposit idx => checkdepositLog e a idx
  | .checkExit idx => checkexitLog e a idx
  | .beginAddress idx => beginaddressLog e a idx
  | .addressAt idx k => addressatLog e a idx k
  | .addressNext idx k => addressnextLog e a idx k
  | .beginQueue idx => beginqueueLog e a idx
  | .queue idx pos acc => queueLog e a idx pos acc
  | .owner false idx pos acc => ownerLog e a idx pos acc
  | .credit false idx pos acc => creditLog e a idx pos acc
  | .bump false idx pos acc => bumpLog e a idx pos acc
  | .beginPay idx acc => beginpayLog e a idx acc
  | .owner true idx pos acc => payownerLog e a idx pos acc
  | .credit true idx pos acc => paycreditLog e a idx pos acc
  | .bump true idx pos acc => paybumpLog e a idx pos acc
  | .balance idx acc => balanceLog e a idx acc
  | .epochAt idx => epochatLog e a idx
  | .write idx => writeLog e a idx ++ validLog e a
  | .valid => validLog e a
  | .invalid => invalidLog e a
  | .done _ => []

def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

def returnAt : Outcome → Nat
  | .overflow => 324
  | _ => 308

theorem blockBound (e : Env) (a : Args) (x : Block) : (blockLog e a x).length ≤ 9 := by
  cases x <;> first | exact of_decide_eq_true rfl | (rename_i pay _ _ _;cases pay <;> exact of_decide_eq_true rfl)

theorem eventBound (e : Env) (a : Args) (l : Tape) : (eventsLog e a l).length ≤ 9*l.length := by
  induction l with
  | nil => simp [eventsLog]
  | cons x l ih =>
    change (blockLog e a x ++ eventsLog e a l).length ≤ _
    rw [List.length_append,List.length_cons]
    have := blockBound e a x
    omega

def Here (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU) : Block → Prop
  | .init =>
      Ready e a.preset 0 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 14 = addr (a.out)
  | .search idx =>
      Ready e a.preset 28 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (a.size - idx) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx)
  | .beginKey idx =>
      Ready e a.preset 32 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (a.size - idx) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx)
  | .keyAt idx k =>
      Ready e a.preset 36 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (a.size - idx) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (k)
  | .keyNext idx k =>
      Ready e a.preset 56 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (a.size - idx) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (k)
  | .hit idx =>
      Ready e a.preset 68 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (a.size - idx) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx)
  | .advance idx =>
      Ready e a.preset 72 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (a.size - idx) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx)
  | .checkDeposit idx =>
      Ready e a.preset 88 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx)
  | .checkExit idx =>
      Ready e a.preset 112 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx)
  | .beginAddress idx =>
      Ready e a.preset 124 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx)
  | .addressAt idx k =>
      Ready e a.preset 128 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (k)
  | .addressNext idx k =>
      Ready e a.preset 148 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.request) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (k)
  | .beginQueue idx =>
      Ready e a.preset 160 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx)
  | .queue idx pos acc =>
      Ready e a.preset 188 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.state+a.start+40*pos) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (a.count-pos) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (acc)
  | .owner false idx pos acc =>
      Ready e a.preset 192 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.state+a.start+40*pos) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (a.count-pos) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (acc)
  | .credit false idx pos acc =>
      Ready e a.preset 200 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.state+a.start+40*pos) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (a.count-pos) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (acc)
  | .bump false idx pos acc =>
      Ready e a.preset 212 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (a.state+a.start+40*pos) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (a.count-pos) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (acc)
  | .beginPay idx acc =>
      Ready e a.preset 224 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (acc)
  | .owner true idx pos acc =>
      Ready e a.preset 240 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (payBase a+56*pos) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (length a-pos) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (acc)
  | .credit true idx pos acc =>
      Ready e a.preset 248 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (payBase a+56*pos) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (length a-pos) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (acc)
  | .bump true idx pos acc =>
      Ready e a.preset 260 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 11 = addr (payBase a+56*pos) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 13 = addr (length a-pos) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 16 = addr (idx) ∧
      s.reg 17 = addr (acc)
  | .balance idx acc =>
      Ready e a.preset 272 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 17 = addr (acc)
  | .epochAt idx =>
      Ready e a.preset 276 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 10 = addr (a.state) ∧
      s.reg 12 = addr (a.config) ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx)
  | .write idx =>
      Ready e a.preset 296 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 14 = addr (a.out) ∧
      s.reg 15 = addr (record a idx) ∧
      s.reg 5 = addr (deadline a)
  | .valid =>
      Ready e a.preset 300 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 14 = addr (a.out)
  | .invalid =>
      Ready e a.preset 312 u s ∧
      s.mem = m ∧
      Held e s ∧
      s.reg 14 = addr (a.out)
  | .done o =>
      Ready e a.preset (returnAt o) u s ∧
      Held e s ∧
      Unchanged m a s.mem ∧
      s.reg 10 = addr 0 ∧
      Stored a m s.mem o

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
