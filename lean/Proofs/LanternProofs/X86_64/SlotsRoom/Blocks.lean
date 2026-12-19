import LanternProofs.X86_64.SlotsRoom.Init
import LanternProofs.X86_64.SlotsRoom.Epochs
import LanternProofs.X86_64.SlotsRoom.Batches
import LanternProofs.X86_64.SlotsRoom.Field
import LanternProofs.X86_64.SlotsRoom.Limit
import LanternProofs.X86_64.SlotsRoom.EndOfPart
import LanternProofs.X86_64.SlotsRoom.Used
import LanternProofs.X86_64.SlotsRoom.Growth
import LanternProofs.X86_64.SlotsRoom.Turn
import LanternProofs.X86_64.SlotsRoom.Stop
import LanternProofs.X86_64.SlotsRoom.Registry
import LanternProofs.X86_64.SlotsRoom.Scratch
import LanternProofs.X86_64.SlotsRoom.Epoch
import LanternProofs.X86_64.SlotsRoom.Prior
import LanternProofs.X86_64.SlotsRoom.BeginScan
import LanternProofs.X86_64.SlotsRoom.More
import LanternProofs.X86_64.SlotsRoom.Item
import LanternProofs.X86_64.SlotsRoom.Next
import LanternProofs.X86_64.SlotsRoom.Empty
import LanternProofs.X86_64.SlotsRoom.Report
import LanternProofs.SlotsRoom
import LanternProofs.X86_64.SlotsRoom.Frame
namespace Lantern.X86_64.SlotsRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SlotsRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .x86_64 (backend e m a) :=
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

end Lantern.X86_64.SlotsRoom
