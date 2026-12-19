import LanternProofs.ValidatorSweepMatching
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Scratch
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Limit
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Init
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Prep
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Bound
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Count
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Full
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Valid
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Open
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.PT
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.PK
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.PA
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.PN
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Switch
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.WT
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.WK
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.WA
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.WN
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Balance
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.PrefixTest
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Other
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Due
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Positive
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Direct
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Cap
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Grow
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.EffectiveTest
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Excess
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Reduce
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Check
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Pay
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Address0
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Address1
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Address2
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Bump
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Cycle
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Wrap
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Increment
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Done
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Short
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Invalid
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Bad
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Overflow
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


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
  | .done => 616
  | .short => 624
  | .invalid => 632
  | .bad => 640
  | .overflow => 648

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

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
