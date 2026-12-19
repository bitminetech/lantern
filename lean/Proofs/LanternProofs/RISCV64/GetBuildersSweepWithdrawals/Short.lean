import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuildersSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)

def shortLog (e : Env) (_a : Args) : List Event := [
    quiet e 532]


theorem runShort (_ha : admitted e m a)
    (h : Ready e a.preset 532 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 536 v t ∧
      Segment e u s v t (shortLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (1) := by
  let s532 := s
  have h532 : Ready e a.preset 532 u s532 := h
  have k532 : Held e s532 := keep
  have b532 : s532.mem = s.mem := rfl
  obtain ⟨u536,s536,h536,p532,z532⟩ := writeReg h532 (by decide) (by decide) (addi 10 0 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode532 a.preset _ h532.board) (lantern_store_size.retireAddi _ _ h532.agree h532.board 10 0 1) rfl 10 (by decide)
    (s532.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h532.pc,h532.sp,rfl,rfl⟩)
  have x532 : s536.reg 10 = addr (1) := by rw [z532.value,show s532.reg 0 = 0 from rfl];rfl
  have m532 := z532.mem
  have k536 := k532.put z532 (by unfold Guard;decide)
  have b536 : s536.mem = s.mem := by rw [m532]
  exact ⟨_,
    _,
    h536,
    p532,
    b536,
    k536,
    x532⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
