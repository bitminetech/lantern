import LanternProofs.PartialSweepMatching
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Scratch
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Limit
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Init
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Prep
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Bound
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Count
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Full
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Due
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Valid
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Open
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.PT
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.PK
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.PA
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.PN
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Switch
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.WT
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.WK
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.WA
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.WN
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Balance
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.ExitTest
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.EffectiveTest
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Excess
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Reduce
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Clip
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Check
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Pay
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Address0
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Address1
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Address2
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Bump
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Cycle
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Increment
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Done
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Short
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Invalid
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Bad
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Overflow
import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetPendingPartialWithdrawals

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

def returnAt : EndAt → Nat
  | .done => 592
  | .short => 600
  | .invalid => 608
  | .bad => 616
  | .overflow => 624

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

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
