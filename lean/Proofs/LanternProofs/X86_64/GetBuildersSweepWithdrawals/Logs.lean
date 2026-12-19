import LanternProofs.BuilderSweepMatching
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Scratch
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Limit
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Init
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Prep
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Bound
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Count
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Full
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Valid
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Open
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.PT
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.PK
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.PA
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.PN
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Switch
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.WT
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.WK
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.WA
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.WN
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Due
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Balance
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Check
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Pay
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Address0
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Address1
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Address2
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Bump
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Cycle
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Wrap
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Increment
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Done
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Short
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Invalid
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Bad
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Overflow
import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuildersSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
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
  | .valid => validLog e a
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
  | .due idx => dueLog e a idx
  | .balance idx => balanceLog e a idx
  | .check => checkLog e a
  | .pay pos => payLog e a pos
  | .address0 idx pos => address0Log e a idx pos
  | .address1 idx pos => address1Log e a idx pos
  | .address2 idx pos => address2Log e a idx pos
  | .bump => bumpLog e a
  | .cycle => cycleLog e a
  | .wrap => wrapLog e a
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
  | .valid => validData e a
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
  | .due idx => dueData e a idx
  | .balance idx => balanceData e a idx
  | .check => checkData e a
  | .pay pos => payData e a pos
  | .address0 idx pos => address0Data e a idx pos
  | .address1 idx pos => address1Data e a idx pos
  | .address2 idx pos => address2Data e a idx pos
  | .bump => bumpData e a
  | .cycle => cycleData e a
  | .wrap => wrapData e a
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
  | .done => 412
  | .short => 418
  | .invalid => 424
  | .bad => 430
  | .overflow => 436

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

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals
