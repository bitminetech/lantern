import LanternProofs.X86_64.BoostApplies.Start
import LanternProofs.X86_64.BoostApplies.Vtest
import LanternProofs.X86_64.BoostApplies.Select
import LanternProofs.X86_64.BoostApplies.Present
import LanternProofs.X86_64.BoostApplies.AddWeight
import LanternProofs.X86_64.BoostApplies.NextV
import LanternProofs.X86_64.BoostApplies.ThresholdTest
import LanternProofs.X86_64.BoostApplies.Weak
import LanternProofs.X86_64.BoostApplies.Btest
import LanternProofs.X86_64.BoostApplies.ParentTest
import LanternProofs.X86_64.BoostApplies.TimeTest
import LanternProofs.X86_64.BoostApplies.AuthorTest
import LanternProofs.X86_64.BoostApplies.SlotTest
import LanternProofs.X86_64.BoostApplies.NextB
import LanternProofs.X86_64.BoostApplies.Allow
import LanternProofs.X86_64.BoostApplies.Deny
import LanternProofs.X86_64.BoostApplies.Overflow
import LanternProofs.X86_64.BoostApplies.Invalid
import LanternProofs.BoostApplies.Safety

namespace Lantern.X86_64.BoostApplies

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BoostApplies Lantern.Contract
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

end Lantern.X86_64.BoostApplies
