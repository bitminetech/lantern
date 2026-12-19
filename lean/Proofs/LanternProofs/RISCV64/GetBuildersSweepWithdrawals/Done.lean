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

def doneLog (e : Env) (_a : Args) : List Event := [
    quiet e 524]


theorem runDone (_ha : admitted e m a)
    (h : Ready e a.preset 524 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 528 v t ∧
      Segment e u s v t (doneLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s524 := s
  have h524 : Ready e a.preset 524 u s524 := h
  have k524 : Held e s524 := keep
  have b524 : s524.mem = s.mem := rfl
  obtain ⟨u528,s528,h528,p524,z524⟩ := writeReg h524 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode524 a.preset _ h524.board) (lantern_store_size.retireAddi _ _ h524.agree h524.board 10 0 0) rfl 10 (by decide)
    (s524.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h524.pc,h524.sp,rfl,rfl⟩)
  have x524 : s528.reg 10 = addr (0) := by rw [z524.value,show s524.reg 0 = 0 from rfl];rfl
  have m524 := z524.mem
  have k528 := k524.put z524 (by unfold Guard;decide)
  have b528 : s528.mem = s.mem := by rw [m524]
  exact ⟨_,
    _,
    h528,
    p524,
    b528,
    k528,
    x524⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
