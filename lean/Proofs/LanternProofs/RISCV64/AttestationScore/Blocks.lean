import LanternProofs.RISCV64.AttestationScore.Start
import LanternProofs.RISCV64.AttestationScore.InitRows
import LanternProofs.RISCV64.AttestationScore.InitSum
import LanternProofs.RISCV64.AttestationScore.Vtest
import LanternProofs.RISCV64.AttestationScore.Select
import LanternProofs.RISCV64.AttestationScore.LatestTest
import LanternProofs.RISCV64.AttestationScore.ModeTest
import LanternProofs.RISCV64.AttestationScore.ParentTest
import LanternProofs.RISCV64.AttestationScore.ParentStatus
import LanternProofs.RISCV64.AttestationScore.SlotTest
import LanternProofs.RISCV64.AttestationScore.BitTest
import LanternProofs.RISCV64.AttestationScore.FullTest
import LanternProofs.RISCV64.AttestationScore.SetFull
import LanternProofs.RISCV64.AttestationScore.SetEmpty
import LanternProofs.RISCV64.AttestationScore.SetPending
import LanternProofs.RISCV64.AttestationScore.WalkTest
import LanternProofs.RISCV64.AttestationScore.StepUp
import LanternProofs.RISCV64.AttestationScore.Follow
import LanternProofs.RISCV64.AttestationScore.SameRoot
import LanternProofs.RISCV64.AttestationScore.PendingTest
import LanternProofs.RISCV64.AttestationScore.MatchStatus
import LanternProofs.RISCV64.AttestationScore.AddWeight
import LanternProofs.RISCV64.AttestationScore.Carry
import LanternProofs.RISCV64.AttestationScore.NextV
import LanternProofs.RISCV64.AttestationScore.FinalTest
import LanternProofs.RISCV64.AttestationScore.Publish
import LanternProofs.RISCV64.AttestationScore.Overflow
import LanternProofs.RISCV64.AttestationScore.Unknown
import LanternProofs.AttestationScore.Safety

namespace Lantern.Proofs.RISCV64.AttestationScore

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .riscv64 (backend e m a) :=
  ⟨blockStart ha he,
   blockInitRows ha he,
   blockInitSum ha he,
   blockVtest ha he,
   blockSelect ha he,
   blockLatestTest ha he,
   blockModeTest ha he,
   blockParentTest ha he,
   blockParentStatus ha he,
   blockSlotTest ha he,
   blockBitTest ha he,
   blockFullTest ha he,
   blockSetFull ha he,
   blockSetEmpty ha he,
   blockSetPending ha he,
   blockWalkTest ha he,
   blockStepUp ha he,
   blockFollow ha he,
   blockSameRoot ha he,
   blockPendingTest ha he,
   blockMatchStatus ha he,
   blockAddWeight ha he,
   blockCarry ha he,
   blockNextV ha he,
   blockFinalTest ha he,
   blockPublish ha he,
   blockOverflow ha he,
   blockUnknown ha he⟩

end Lantern.Proofs.RISCV64.AttestationScore
