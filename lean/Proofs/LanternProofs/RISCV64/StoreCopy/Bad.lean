import LanternProofs.StoreResizeArithmetic
import LanternProofs.RISCV64.StoreCopy.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def badLog (e : Env) (_a : Args) : List Event := [
    quiet e 408]


theorem runBad (_ha : admitted e m a)
    (h : Ready e a.preset 408 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 412 v t ∧
      Segment e u s v t (badLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (1) := by
  let s408 := s
  have h408 : Ready e a.preset 408 u s408 := h
  have k408 : Held e s408 := keep
  have b408 : s408.mem = s.mem := rfl
  obtain ⟨u412,s412,h412,p408,z408⟩ := writeReg h408 (by decide) (by decide) (addi 10 0 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode408 a.preset _ h408.board) (lantern_store_size.retireAddi _ _ h408.agree h408.board 10 0 1) rfl 10 (by decide)
    (s408.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h408.pc,h408.sp,rfl,rfl⟩)
  have x408 : s412.reg 10 = addr (1) := by rw [z408.value,show s408.reg 0 = 0 from rfl];rfl
  have m408 := z408.mem
  have k412 := k408.put z408 (by unfold Guard;decide)
  have b412 : s412.mem = s.mem := by rw [m408]
  exact ⟨_,
    _,
    h412,
    p408,
    b412,
    k412,
    x408⟩

end Lantern.Proofs.RISCV64.StoreCopy
