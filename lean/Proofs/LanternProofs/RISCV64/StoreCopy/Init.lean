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
def initLog (e : Env) (_a : Args) : List Event := [
    quiet e 368]


theorem runInit (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 368 u s)
    (keep : Held e s)
    (g15 : s.reg 15 = addr (a.validators-a.count))
    (g17 : s.reg 17 = addr (cell a a.count)) :
    ∃ v t, Ready e a.preset 372 v t ∧
      Segment e u s v t (initLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 15 = addr (a.validators-a.count) ∧
      t.reg 17 = addr (cell a a.count) ∧
      t.reg 14 = addr (2^64-1) := by
  let s368 := s
  have h368 : Ready e a.preset 368 u s368 := h
  have k368 : Held e s368 := keep
  have b368 : s368.mem = s.mem := rfl
  obtain ⟨u372,s372,h372,p368,z368⟩ := writeReg h368 (by decide) (by decide) (addi 14 0 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode368 a.preset _ h368.board) (lantern_store_size.retireAddi _ _ h368.agree h368.board 14 0 4095) rfl 14 (by decide)
    (s368.reg 0 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h368.pc,h368.sp,rfl,rfl⟩)
  have x368 : s372.reg 14 = addr (18446744073709551615) := by rw [z368.value,show s368.reg 0 = 0 from rfl];rfl
  have m368 := z368.mem
  have k372 := k368.put z368 (by unfold Guard;decide)
  have b372 : s372.mem = s.mem := by rw [m368]
  exact ⟨_,
    _,
    h372,
    p368,
    b372,
    k372,
    (by rw [z368.other 15 (by decide), g15]),
    (by rw [z368.other 17 (by decide), g17]),
    (by rw [x368];rfl)⟩

end Lantern.Proofs.RISCV64.StoreCopy
