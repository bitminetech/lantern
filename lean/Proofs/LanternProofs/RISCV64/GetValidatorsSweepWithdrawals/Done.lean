import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}

open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)

def doneLog (e : Env) (_a : Args) : List Event := [
    quiet e 612]


theorem runDone (_ha : admitted e m a)
    (h : Ready e a.mode 612 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.mode 616 v t ∧
      Segment e u s v t (doneLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s612 := s
  have h612 : Ready e a.mode 612 u s612 := h
  have k612 : Held e s612 := keep
  have b612 : s612.mem = s.mem := rfl
  obtain ⟨u616,s616,h616,p612,z612⟩ := writeReg h612 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode612 a.mode _ h612.board) (lantern_store_size.retireAddi _ _ h612.agree h612.board 10 0 0) rfl 10 (by decide)
    (s612.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h612.pc,h612.sp,rfl,rfl⟩)
  have x612 : s616.reg 10 = addr (0) := by rw [z612.value,show s612.reg 0 = 0 from rfl];rfl
  have m612 := z612.mem
  have k616 := k612.put z612 (by unfold Guard;decide)
  have b616 : s616.mem = s.mem := by rw [m612]
  exact ⟨_,
    _,
    h616,
    p612,
    b616,
    k616,
    x612⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
