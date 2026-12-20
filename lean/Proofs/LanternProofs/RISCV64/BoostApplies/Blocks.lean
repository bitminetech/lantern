import LanternProofs.RISCV64.BoostApplies.Start
import LanternProofs.RISCV64.BoostApplies.Vtest
import LanternProofs.RISCV64.BoostApplies.Select
import LanternProofs.RISCV64.BoostApplies.Present
import LanternProofs.RISCV64.BoostApplies.AddWeight
import LanternProofs.RISCV64.BoostApplies.NextV
import LanternProofs.RISCV64.BoostApplies.ThresholdTest
import LanternProofs.RISCV64.BoostApplies.Weak
import LanternProofs.RISCV64.BoostApplies.Btest
import LanternProofs.RISCV64.BoostApplies.ParentTest
import LanternProofs.RISCV64.BoostApplies.TimeTest
import LanternProofs.RISCV64.BoostApplies.AuthorTest
import LanternProofs.RISCV64.BoostApplies.SlotTest
import LanternProofs.RISCV64.BoostApplies.NextB
import LanternProofs.RISCV64.BoostApplies.Allow
import LanternProofs.RISCV64.BoostApplies.Deny
import LanternProofs.RISCV64.BoostApplies.Overflow
import LanternProofs.RISCV64.BoostApplies.Invalid
import LanternProofs.BoostApplies.Safety

namespace Lantern.Proofs.RISCV64.BoostApplies

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BoostApplies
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
   blockVtest ha he,
   blockSelect ha he,
   blockPresent ha he,
   blockAddWeight ha he,
   blockNextV ha he,
   blockThresholdTest ha he,
   blockWeak ha he,
   blockBtest ha he,
   blockParentTest ha he,
   blockTimeTest ha he,
   blockAuthorTest ha he,
   blockSlotTest ha he,
   blockNextB ha he,
   blockAllow ha he,
   blockDeny ha he,
   blockOverflow ha he,
   blockInvalid ha he⟩

end Lantern.Proofs.RISCV64.BoostApplies
