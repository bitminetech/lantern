import LanternProofs.ProcessBuilderExitRequest.Stored
import LanternProofs.ARM64.ProcessBuilderExitRequest.Init
import LanternProofs.ARM64.ProcessBuilderExitRequest.Search
import LanternProofs.ARM64.ProcessBuilderExitRequest.BeginKey
import LanternProofs.ARM64.ProcessBuilderExitRequest.KeyAt
import LanternProofs.ARM64.ProcessBuilderExitRequest.KeyNext
import LanternProofs.ARM64.ProcessBuilderExitRequest.Hit
import LanternProofs.ARM64.ProcessBuilderExitRequest.Advance
import LanternProofs.ARM64.ProcessBuilderExitRequest.CheckDeposit
import LanternProofs.ARM64.ProcessBuilderExitRequest.CheckExit
import LanternProofs.ARM64.ProcessBuilderExitRequest.BeginAddress
import LanternProofs.ARM64.ProcessBuilderExitRequest.AddressAt
import LanternProofs.ARM64.ProcessBuilderExitRequest.AddressNext
import LanternProofs.ARM64.ProcessBuilderExitRequest.BeginQueue
import LanternProofs.ARM64.ProcessBuilderExitRequest.Queue
import LanternProofs.ARM64.ProcessBuilderExitRequest.Owner
import LanternProofs.ARM64.ProcessBuilderExitRequest.Credit
import LanternProofs.ARM64.ProcessBuilderExitRequest.Bump
import LanternProofs.ARM64.ProcessBuilderExitRequest.BeginPay
import LanternProofs.ARM64.ProcessBuilderExitRequest.PayOwner
import LanternProofs.ARM64.ProcessBuilderExitRequest.PayCredit
import LanternProofs.ARM64.ProcessBuilderExitRequest.PayBump
import LanternProofs.ARM64.ProcessBuilderExitRequest.Balance
import LanternProofs.ARM64.ProcessBuilderExitRequest.EpochAt
import LanternProofs.ARM64.ProcessBuilderExitRequest.Write
import LanternProofs.ARM64.ProcessBuilderExitRequest.Valid
import LanternProofs.ARM64.ProcessBuilderExitRequest.Invalid
namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.ProcessBuilderExitRequest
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
  | .overflow => 86
  | _ => 82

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

def Here (e : Env) (m : Reference.Memory) (a : Args) (s : State) : Block → Prop
  | .init =>
      Ready e 0 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 4 = addr (a.out)
  | .search idx =>
      Ready e 7 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (a.size - idx) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx)
  | .beginKey idx =>
      Ready e 8 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (a.size - idx) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx)
  | .keyAt idx k =>
      Ready e 9 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (a.size - idx) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (k)
  | .keyNext idx k =>
      Ready e 15 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (a.size - idx) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (k)
  | .hit idx =>
      Ready e 18 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (a.size - idx) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx)
  | .advance idx =>
      Ready e 19 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (a.size - idx) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx)
  | .checkDeposit idx =>
      Ready e 23 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx)
  | .checkExit idx =>
      Ready e 30 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx)
  | .beginAddress idx =>
      Ready e 33 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx)
  | .addressAt idx k =>
      Ready e 34 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (k)
  | .addressNext idx k =>
      Ready e 40 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.request) ∧
      get s 2 = addr (a.config) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (k)
  | .beginQueue idx =>
      Ready e 43 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 2 = addr (a.config) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx)
  | .queue idx pos acc =>
      Ready e 50 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.state+a.start+40*pos) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (a.count-pos) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (acc)
  | .owner false idx pos acc =>
      Ready e 51 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.state+a.start+40*pos) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (a.count-pos) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (acc)
  | .credit false idx pos acc =>
      Ready e 54 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.state+a.start+40*pos) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (a.count-pos) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (acc)
  | .bump false idx pos acc =>
      Ready e 57 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (a.state+a.start+40*pos) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (a.count-pos) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (acc)
  | .beginPay idx acc =>
      Ready e 60 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 2 = addr (a.config) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (acc)
  | .owner true idx pos acc =>
      Ready e 64 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (payBase a+56*pos) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (length a-pos) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (acc)
  | .credit true idx pos acc =>
      Ready e 67 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (payBase a+56*pos) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (length a-pos) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (acc)
  | .bump true idx pos acc =>
      Ready e 70 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 1 = addr (payBase a+56*pos) ∧
      get s 2 = addr (a.config) ∧
      get s 3 = addr (length a-pos) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 6 = addr (idx) ∧
      get s 7 = addr (acc)
  | .balance idx acc =>
      Ready e 73 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 2 = addr (a.config) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 7 = addr (acc)
  | .epochAt idx =>
      Ready e 74 s ∧
      s.mem.read8 = m ∧
      get s 0 = addr (a.state) ∧
      get s 2 = addr (a.config) ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx)
  | .write idx =>
      Ready e 79 s ∧
      s.mem.read8 = m ∧
      get s 4 = addr (a.out) ∧
      get s 5 = addr (record a idx) ∧
      get s 8 = addr (deadline a)
  | .valid =>
      Ready e 80 s ∧
      s.mem.read8 = m ∧
      get s 4 = addr (a.out)
  | .invalid =>
      Ready e 83 s ∧
      s.mem.read8 = m ∧
      get s 4 = addr (a.out)
  | .done o =>
      Ready e (returnAt o) s ∧
      Unchanged m a s.mem.read8 ∧
      get s 0 = addr 0 ∧
      Stored a m s.mem.read8 o

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
