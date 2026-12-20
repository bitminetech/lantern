import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Edges


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

variable {l : List Event}

theorem Computation.safe (ha : Admitted e m a) (he : Entry m a)
    (c : Computation e m a s t l) : Safe e a l := by
  cases c with
  | direct _ => exact (safeTestCache ha he).join (safeFallback ha he)
  | overflow _ _ seeded =>
    exact ((safeTestCache ha he).join (seeded.safe ha he)).join (safeFallback ha he)
  | checked present _ seeded keyed searched pick =>
    have hc : Cache m a := by simpa only [ite_eq_right present] using he.cache
    exact ((((safeTestCache ha he).join (seeded.safe ha he)).join (keyed.safe ha he)).join
      (searched.safe ha he hc)).join (safeLookup ha he pick)

theorem Execution.safe (ha : Admitted e m a) (he : Entry m a)
    (h : Execution e m a l) : Safe e a l := by
  cases h with
  | short _ => exact (safeBegin ha he).join ((safeEnd ha he true).join (safeReturn ha he true))
  | full _ performed => exact (safeBegin ha he).join ((performed.safe ha he).join
      ((safeEnd ha he false).join (safeReturn ha he false)))

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
