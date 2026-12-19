import LanternProofs.RISCV64.SlotsRoom.Init
import LanternProofs.RISCV64.SlotsRoom.Epochs
import LanternProofs.RISCV64.SlotsRoom.Batches
import LanternProofs.RISCV64.SlotsRoom.Field
import LanternProofs.RISCV64.SlotsRoom.Limit
import LanternProofs.RISCV64.SlotsRoom.EndOfPart
import LanternProofs.RISCV64.SlotsRoom.Used
import LanternProofs.RISCV64.SlotsRoom.Growth
import LanternProofs.RISCV64.SlotsRoom.Turn
import LanternProofs.RISCV64.SlotsRoom.Stop
import LanternProofs.RISCV64.SlotsRoom.Registry
import LanternProofs.RISCV64.SlotsRoom.Scratch
import LanternProofs.RISCV64.SlotsRoom.Epoch
import LanternProofs.RISCV64.SlotsRoom.Prior
import LanternProofs.RISCV64.SlotsRoom.BeginScan
import LanternProofs.RISCV64.SlotsRoom.More
import LanternProofs.RISCV64.SlotsRoom.Item
import LanternProofs.RISCV64.SlotsRoom.Next
import LanternProofs.RISCV64.SlotsRoom.Empty
import LanternProofs.RISCV64.SlotsRoom.Report
import LanternProofs.SlotsRoom
import LanternProofs.RISCV64.SlotsRoom.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.SlotsRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .riscv64 (backend e m a) :=
  ⟨blockInit ha he,
   blockEpochs ha he,
   blockBatches ha he,
   blockField ha he,
   blockLimit ha he,
   blockEndOfPart ha he,
   blockUsed ha he,
   blockGrowth ha he,
   blockTurn ha he,
   blockStop ha he,
   blockRegistry ha he,
   blockScratch ha he,
   blockEpoch ha he,
   blockPrior ha he,
   blockBeginScan ha he,
   blockMore ha he,
   blockItem ha he,
   blockNext ha he,
   blockEmpty ha he,
   blockReport ha he,
   blockError ha he⟩

end Lantern.Proofs.RISCV64.SlotsRoom
