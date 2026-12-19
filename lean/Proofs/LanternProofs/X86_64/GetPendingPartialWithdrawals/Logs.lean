import LanternProofs.PartialSweepMatching
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Scratch
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Limit
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Init
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Prep
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Bound
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Count
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Full
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Due
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Valid
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Open
import LanternProofs.X86_64.GetPendingPartialWithdrawals.PT
import LanternProofs.X86_64.GetPendingPartialWithdrawals.PK
import LanternProofs.X86_64.GetPendingPartialWithdrawals.PA
import LanternProofs.X86_64.GetPendingPartialWithdrawals.PN
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Switch
import LanternProofs.X86_64.GetPendingPartialWithdrawals.WT
import LanternProofs.X86_64.GetPendingPartialWithdrawals.WK
import LanternProofs.X86_64.GetPendingPartialWithdrawals.WA
import LanternProofs.X86_64.GetPendingPartialWithdrawals.WN
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Balance
import LanternProofs.X86_64.GetPendingPartialWithdrawals.ExitTest
import LanternProofs.X86_64.GetPendingPartialWithdrawals.EffectiveTest
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Excess
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Reduce
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Clip
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Check
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Pay
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Address0
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Address1
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Address2
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Bump
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Cycle
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Increment
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Done
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Short
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Invalid
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Bad
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Overflow
import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetPendingPartialWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}

def blockLog (e : Env) (a : Args) : Block → Log
  | .scratch => scratchLog e a
  | .limitCheck => limitLog e a
  | .init => initLog e a
  | .prep => prepLog e a
  | .bound => boundLog e a
  | .count => countLog e a
  | .full => fullLog e a
  | .due k => dueLog e a k
  | .valid k => validLog e a k
  | .start => openLog e a
  | .test true => ptLog e a
  | .key true j => pkLog e a j
  | .amount true j => paLog e a j
  | .step true => pnLog e a
  | .switch => switchLog e a
  | .test false => wtLog e a
  | .key false j => wkLog e a j
  | .amount false j => waLog e a j
  | .step false => wnLog e a
  | .balance idx => balanceLog e a idx
  | .exitTest idx => exittestLog e a idx
  | .effectiveTest idx => effectivetestLog e a idx
  | .excess => excessLog e a
  | .reduce k => reduceLog e a k
  | .clip => clipLog e a
  | .check => checkLog e a
  | .pay pos => payLog e a pos
  | .address0 idx pos => address0Log e a idx pos
  | .address1 idx pos => address1Log e a idx pos
  | .address2 idx pos => address2Log e a idx pos
  | .bump => bumpLog e a
  | .cycle => cycleLog e a
  | .increment => incrementLog e a
  | .done => doneLog e a
  | .short => shortLog e a
  | .invalid => invalidLog e a
  | .bad => badLog e a
  | .overflow => overflowLog e a

def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

theorem appLog (e : Env) (a : Args) (x y : Tape) :
    eventsLog e a (x++y) = eventsLog e a x ++ eventsLog e a y := List.flatMap_append

def blockData (e : Env) (a : Args) : Block → List DataAccess
  | .scratch => scratchData e a
  | .limitCheck => limitData e a
  | .init => initData e a
  | .prep => prepData e a
  | .bound => boundData e a
  | .count => countData e a
  | .full => fullData e a
  | .due k => dueData e a k
  | .valid k => validData e a k
  | .start => openData e a
  | .test true => ptData e a
  | .key true j => pkData e a j
  | .amount true j => paData e a j
  | .step true => pnData e a
  | .switch => switchData e a
  | .test false => wtData e a
  | .key false j => wkData e a j
  | .amount false j => waData e a j
  | .step false => wnData e a
  | .balance idx => balanceData e a idx
  | .exitTest idx => exittestData e a idx
  | .effectiveTest idx => effectivetestData e a idx
  | .excess => excessData e a
  | .reduce k => reduceData e a k
  | .clip => clipData e a
  | .check => checkData e a
  | .pay pos => payData e a pos
  | .address0 idx pos => address0Data e a idx pos
  | .address1 idx pos => address1Data e a idx pos
  | .address2 idx pos => address2Data e a idx pos
  | .bump => bumpData e a
  | .cycle => cycleData e a
  | .increment => incrementData e a
  | .done => doneData e a
  | .short => shortData e a
  | .invalid => invalidData e a
  | .bad => badData e a
  | .overflow => overflowData e a

def eventsData (e : Env) (a : Args) (path : Tape) := path.flatMap (blockData e a)

theorem appData (e : Env) (a : Args) (x y : Tape) :
    eventsData e a (x++y) = eventsData e a x ++ eventsData e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 458
  | .short => 464
  | .invalid => 470
  | .bad => 476
  | .overflow => 482

theorem blockBound (e : Env) (a : Args) (x : Block) : (blockLog e a x).length ≤ 16 := by
  cases x with
  | test p | step p | key p _ | amount p _ => cases p <;> exact of_decide_eq_true rfl
  | _ => exact of_decide_eq_true rfl

theorem eventBound (e : Env) (a : Args) (l : Tape) : (eventsLog e a l).length ≤ 16*l.length := by
  induction l with
  | nil => simp [eventsLog]
  | cons x l ih =>
    change (blockLog e a x ++ eventsLog e a l).length ≤ _
    rw [List.length_append,List.length_cons]
    have := blockBound e a x
    omega

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
