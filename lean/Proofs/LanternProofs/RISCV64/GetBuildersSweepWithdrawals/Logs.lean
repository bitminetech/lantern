import LanternProofs.BuilderSweepMatching
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Scratch
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Limit
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Init
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Prep
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Bound
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Count
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Full
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Valid
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Open
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.PT
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.PK
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.PA
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.PN
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Switch
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.WT
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.WK
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.WA
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.WN
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Due
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Balance
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Check
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Pay
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Address0
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Address1
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Address2
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Bump
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Cycle
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Wrap
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Increment
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Done
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Short
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Invalid
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Bad
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Overflow
import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuildersSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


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
  | .done => 528
  | .short => 536
  | .invalid => 544
  | .bad => 552
  | .overflow => 560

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

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
