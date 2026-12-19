import LanternProofs.ValidatorSweepMatching
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Scratch
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Limit
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Init
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Prep
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Bound
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Count
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Full
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Valid
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Open
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.PT
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.PK
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.PA
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.PN
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Switch
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.WT
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.WK
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.WA
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.WN
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Balance
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.PrefixTest
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Other
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Due
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Positive
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Direct
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Cap
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Grow
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.EffectiveTest
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Excess
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Reduce
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Check
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Pay
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Address0
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Address1
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Address2
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Bump
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Cycle
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Wrap
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Increment
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Done
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Short
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Invalid
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Bad
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Overflow
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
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


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}

def blockLog (e : Env) (a : Args) : Block → List Event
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
  | .balance idx => balanceLog e a idx
  | .prefixTest idx => prefixtestLog e a idx
  | .other => otherLog e a
  | .due idx => dueLog e a idx
  | .positive => positiveLog e a
  | .direct => directLog e a
  | .cap idx => capLog e a idx
  | .grow => growLog e a
  | .effectiveTest idx => effectivetestLog e a idx
  | .excess => excessLog e a
  | .reduce => reduceLog e a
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

def returnAt : EndAt → Nat
  | .done => 166
  | .short => 168
  | .invalid => 170
  | .bad => 172
  | .overflow => 174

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

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
