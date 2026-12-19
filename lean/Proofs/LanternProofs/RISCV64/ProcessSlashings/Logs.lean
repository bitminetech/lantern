import LanternProofs.RISCV64.ProcessSlashings.Scratch
import LanternProofs.RISCV64.ProcessSlashings.Init
import LanternProofs.RISCV64.ProcessSlashings.Test
import LanternProofs.RISCV64.ProcessSlashings.Activation
import LanternProofs.RISCV64.ProcessSlashings.Exit
import LanternProofs.RISCV64.ProcessSlashings.Sum
import LanternProofs.RISCV64.ProcessSlashings.Next
import LanternProofs.RISCV64.ProcessSlashings.Floor
import LanternProofs.RISCV64.ProcessSlashings.Raise
import LanternProofs.RISCV64.ProcessSlashings.Setup
import LanternProofs.RISCV64.ProcessSlashings.Recent
import LanternProofs.RISCV64.ProcessSlashings.Bump
import LanternProofs.RISCV64.ProcessSlashings.Multiply
import LanternProofs.RISCV64.ProcessSlashings.Cap
import LanternProofs.RISCV64.ProcessSlashings.Limit
import LanternProofs.RISCV64.ProcessSlashings.Fork
import LanternProofs.RISCV64.ProcessSlashings.Rate
import LanternProofs.RISCV64.ProcessSlashings.Enter
import LanternProofs.RISCV64.ProcessSlashings.Scan
import LanternProofs.RISCV64.ProcessSlashings.Flag
import LanternProofs.RISCV64.ProcessSlashings.Due
import LanternProofs.RISCV64.ProcessSlashings.Product
import LanternProofs.RISCV64.ProcessSlashings.Forked
import LanternProofs.RISCV64.ProcessSlashings.Older
import LanternProofs.RISCV64.ProcessSlashings.Extra
import LanternProofs.RISCV64.ProcessSlashings.Balance
import LanternProofs.RISCV64.ProcessSlashings.Clip
import LanternProofs.RISCV64.ProcessSlashings.Write
import LanternProofs.RISCV64.ProcessSlashings.Advance
import LanternProofs.RISCV64.ProcessSlashings.Done
import LanternProofs.RISCV64.ProcessSlashings.Invalid
import LanternProofs.RISCV64.ProcessSlashings.Short
import LanternProofs.RISCV64.ProcessSlashings.Commit
import LanternProofs.RISCV64.ProcessSlashings.StoreSum
import LanternProofs.SlashingPenaltySchedule
import LanternProofs.RISCV64.ProcessSlashings.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}

variable {path : Tape}

def bump0Log (e : Env) (a : Args) : List Event := bumpLog e a

def recent1Log (e : Env) (a : Args) (idx : Nat) : List Event := recentLog e a (idx+1)

def recent2Log (e : Env) (a : Args) (idx : Nat) : List Event := recentLog e a (idx+2)

def recent3Log (e : Env) (a : Args) (idx : Nat) : List Event := recentLog e a (idx+3)

def blockLog (e : Env) (a : Args) : Block → List Event
  | .scratch => scratchLog e a
  | .init => initLog e a
  | .test => testLog e a
  | .activation idx => activationLog e a idx
  | .exit idx => exitLog e a idx
  | .sum idx => sumLog e a idx
  | .next => nextLog e a
  | .floor => floorLog e a
  | .raise => raiseLog e a
  | .setup => setupLog e a
  | .recent idx => recentLog e a idx
  | .bump => bumpLog e a
  | .multiply => multiplyLog e a
  | .cap => capLog e a
  | .limit => limitLog e a
  | .fork => forkLog e a
  | .rate => rateLog e a
  | .enter => enterLog e a
  | .scan => scanLog e a
  | .flag idx => flagLog e a idx
  | .due idx => dueLog e a idx
  | .product idx => productLog e a idx
  | .forked => forkedLog e a
  | .older => olderLog e a
  | .extra => extraLog e a
  | .balance idx => balanceLog e a idx
  | .clip => clipLog e a
  | .write idx => writeLog e a idx
  | .advance => advanceLog e a
  | .done => doneLog e a
  | .invalid => invalidLog e a
  | .short => shortLog e a
  | .commit => commitLog e a
  | .storeSum => storesumLog e a
  | .bump0 => bump0Log e a
  | .recent1 idx => recent1Log e a idx
  | .recent2 idx => recent2Log e a idx
  | .recent3 idx => recent3Log e a idx

def eventsLog (e : Env) (a : Args) (path : Tape) := path.flatMap (blockLog e a)

theorem appLog (e : Env) (a : Args) (x y : Tape) :
    eventsLog e a (x++y) = eventsLog e a x ++ eventsLog e a y := List.flatMap_append

def returnAt : EndAt → Nat
  | .done => 372
  | .invalid => 388
  | .short => 396

theorem blockBound (e : Env) (a : Args) (x : Block) : (blockLog e a x).length ≤ 16 := by
  cases x <;> exact of_decide_eq_true rfl

theorem eventBound (e : Env) (a : Args) (l : Tape) : (eventsLog e a l).length ≤ 16*l.length := by
  induction l with
  | nil => simp [eventsLog]
  | cons x l ih =>
    change (blockLog e a x ++ eventsLog e a l).length ≤ _
    rw [List.length_append,List.length_cons]
    have := blockBound e a x
    omega

end Lantern.Proofs.RISCV64.ProcessSlashings
