import LanternProofs.RISCV64.ProcessInactivityUpdates.Room
import LanternProofs.RISCV64.ProcessInactivityUpdates.Genesis
import LanternProofs.RISCV64.ProcessInactivityUpdates.Final
import LanternProofs.RISCV64.ProcessInactivityUpdates.InvalidTime
import LanternProofs.RISCV64.ProcessInactivityUpdates.Delay
import LanternProofs.RISCV64.ProcessInactivityUpdates.Rate
import LanternProofs.RISCV64.ProcessInactivityUpdates.Init
import LanternProofs.RISCV64.ProcessInactivityUpdates.Test
import LanternProofs.RISCV64.ProcessInactivityUpdates.Activation
import LanternProofs.RISCV64.ProcessInactivityUpdates.ExitCheck
import LanternProofs.RISCV64.ProcessInactivityUpdates.Slashed
import LanternProofs.RISCV64.ProcessInactivityUpdates.Flag
import LanternProofs.RISCV64.ProcessInactivityUpdates.Hit
import LanternProofs.RISCV64.ProcessInactivityUpdates.Dec
import LanternProofs.RISCV64.ProcessInactivityUpdates.Inactive
import LanternProofs.RISCV64.ProcessInactivityUpdates.Withdraw
import LanternProofs.RISCV64.ProcessInactivityUpdates.Miss
import LanternProofs.RISCV64.ProcessInactivityUpdates.Add
import LanternProofs.RISCV64.ProcessInactivityUpdates.Advance
import LanternProofs.RISCV64.ProcessInactivityUpdates.CheckHit
import LanternProofs.RISCV64.ProcessInactivityUpdates.Recover
import LanternProofs.RISCV64.ProcessInactivityUpdates.Clamp
import LanternProofs.RISCV64.ProcessInactivityUpdates.Sub
import LanternProofs.RISCV64.ProcessInactivityUpdates.Store
import LanternProofs.RISCV64.ProcessInactivityUpdates.Next
import LanternProofs.RISCV64.ProcessInactivityUpdates.Done
import LanternProofs.RISCV64.ProcessInactivityUpdates.Short
import LanternProofs.RISCV64.ProcessInactivityUpdates.Invalid
import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)

variable {path : Tape}

def blockLog (e : Env) (a : Args) : Block → List Event
  | .room => roomLog e a
  | .genesis => genesisLog e a
  | .final => finalLog e a
  | .invalidTime => invalidtimeLog e a
  | .delay => delayLog e a
  | .rate => rateLog e a
  | .init => initLog e a
  | .test => testLog e a
  | .activation idx => activationLog e a idx
  | .exitCheck idx => exitcheckLog e a idx
  | .slashed idx => slashedLog e a idx
  | .flag idx => flagLog e a idx
  | .hit idx => hitLog e a idx
  | .dec => decLog e a
  | .inactive idx => inactiveLog e a idx
  | .withdraw idx => withdrawLog e a idx
  | .miss => missLog e a
  | .add idx => addLog e a idx
  | .advance => advanceLog e a
  | .checkHit => checkhitLog e a
  | .recover => recoverLog e a
  | .clamp => clampLog e a
  | .sub => subLog e a
  | .store idx => storeLog e a idx
  | .next => nextLog e a
  | .done => doneLog e a
  | .short => shortLog e a
  | .invalid => invalidLog e a

def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

theorem appLog (e : Env) (a : Args) (x y : Tape) :
    eventsLog e a (x++y) = eventsLog e a x ++ eventsLog e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 280
  | .short => 288
  | .invalid => 304

theorem blockBound (e : Env) (a : Args) (x : Block) : (blockLog e a x).length ≤ 12 := by
  cases x <;> exact of_decide_eq_true rfl

theorem eventBound (e : Env) (a : Args) (l : Tape) : (eventsLog e a l).length ≤ 12*l.length := by
  induction l with
  | nil => simp [eventsLog]
  | cons x l ih =>
    change (blockLog e a x ++ eventsLog e a l).length ≤ _
    rw [List.length_append,List.length_cons]
    have := blockBound e a x
    omega

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
