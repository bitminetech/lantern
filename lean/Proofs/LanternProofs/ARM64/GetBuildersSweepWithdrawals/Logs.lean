import LanternProofs.BuilderSweepMatching
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Scratch
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Limit
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Init
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Prep
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Bound
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Count
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Full
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Valid
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Open
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.PT
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.PK
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.PA
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.PN
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Switch
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.WT
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.WK
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.WA
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.WN
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Due
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Balance
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Check
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Pay
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Address0
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Address1
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Address2
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Bump
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Cycle
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Wrap
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Increment
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Done
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Short
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Invalid
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Bad
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Overflow
import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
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

def returnAt : EndAt → Nat
  | .done => 141
  | .short => 143
  | .invalid => 145
  | .bad => 147
  | .overflow => 149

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

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
