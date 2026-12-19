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
def goodLog (e : Env) (_a : Args) : List Event := [
    quiet e 400]


theorem runGood (_ha : admitted e m a)
    (h : Ready e a.preset 400 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 404 v t ∧
      Segment e u s v t (goodLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s400 := s
  have h400 : Ready e a.preset 400 u s400 := h
  have k400 : Held e s400 := keep
  have b400 : s400.mem = s.mem := rfl
  obtain ⟨u404,s404,h404,p400,z400⟩ := writeReg h400 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode400 a.preset _ h400.board) (lantern_store_size.retireAddi _ _ h400.agree h400.board 10 0 0) rfl 10 (by decide)
    (s400.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h400.pc,h400.sp,rfl,rfl⟩)
  have x400 : s404.reg 10 = addr (0) := by rw [z400.value,show s400.reg 0 = 0 from rfl];rfl
  have m400 := z400.mem
  have k404 := k400.put z400 (by unfold Guard;decide)
  have b404 : s404.mem = s.mem := by rw [m400]
  exact ⟨_,
    _,
    h404,
    p400,
    b404,
    k404,
    x400⟩

end Lantern.Proofs.RISCV64.StoreCopy
