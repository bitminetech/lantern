import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def shortLog (e : Env) (_a : Args) : List Event := [
    quiet e 356]


theorem runShort (_ha : admitted e m a)
    (h : Ready e a.preset 356 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 360 v t ∧
      Segment e u s v t (shortLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (1) := by
  let s356 := s
  have h356 : Ready e a.preset 356 u s356 := h
  have k356 : Held e s356 := keep
  have b356 : s356.mem = s.mem := rfl
  obtain ⟨u360,s360,h360,p356,z356⟩ := writeReg h356 (by decide) (by decide) (addi 10 0 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode356 a.preset _ h356.board) (lantern_store_size.retireAddi _ _ h356.agree h356.board 10 0 1) rfl 10 (by decide)
    (s356.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h356.pc,h356.sp,rfl,rfl⟩)
  have x356 : s360.reg 10 = addr (1) := by rw [z356.value,show s356.reg 0 = 0 from rfl];rfl
  have m356 := z356.mem
  have k360 := k356.put z356 (by unfold Guard;decide)
  have b360 : s360.mem = s.mem := by rw [m356]
  exact ⟨_,
    _,
    h360,
    p356,
    b360,
    k360,
    x356⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
