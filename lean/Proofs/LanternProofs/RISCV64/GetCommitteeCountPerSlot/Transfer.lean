import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Domain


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
set_option maxHeartbeats 5000000

open ForkDataRoot (Put)

theorem framePerm (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+336) :
    ∀ z, Within p n z → ramWindowPred z 1 = true :=
  fun z hz => (ha.entry.stackPerm _ (stacked ha lo hi z hz)).1

theorem stackPut (ha : Admitted e m a) (h : Ready e i u s)
    (sp : s.reg 2 = addr (frame e)) (even : i%2 = 0) (lim : i+4 ≤ length e.pr)
    (d base : Reg) (off : BitVec 12)
    (wide : isRVC (half e.pr (deltas e.layout e.pr) i) = false)
    (dec : Dec32 e.pr (deltas e.layout e.pr) u i (sd d base off))
    (lo : frame e ≤ p) (hi : p+8 ≤ frame e+336) (al : p%8 = 0)
    (ptr : s.reg base + off.signExtend 64 = addr p) {x : Nat} (bound : x < 2^64)
    (val : s.reg d = addr x) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [rwEvent e i true p 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ Stored s.mem t.mem p 8 x :=
  dataWrite ha h sp even lim d base off wide dec (stackFit ha lo hi) al (framePerm ha lo hi)
    (frameSafe ha lo hi) ptr bound val


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
