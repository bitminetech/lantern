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

def badLog (e : Env) (_a : Args) : List Event := [
    quiet e 548]


theorem runBad (_ha : admitted e m a)
    (h : Ready e a.preset 548 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 552 v t ∧
      Segment e u s v t (badLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (31) := by
  let s548 := s
  have h548 : Ready e a.preset 548 u s548 := h
  have k548 : Held e s548 := keep
  have b548 : s548.mem = s.mem := rfl
  obtain ⟨u552,s552,h552,p548,z548⟩ := writeReg h548 (by decide) (by decide) (addi 10 0 31)
    (by generalize a.preset = pr; cases pr <;> decide) (decode548 a.preset _ h548.board) (lantern_store_size.retireAddi _ _ h548.agree h548.board 10 0 31) rfl 10 (by decide)
    (s548.reg 0 + (31 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h548.pc,h548.sp,rfl,rfl⟩)
  have x548 : s552.reg 10 = addr (31) := by rw [z548.value,show s548.reg 0 = 0 from rfl];rfl
  have m548 := z548.mem
  have k552 := k548.put z548 (by unfold Guard;decide)
  have b552 : s552.mem = s.mem := by rw [m548]
  exact ⟨_,
    _,
    h552,
    p548,
    b552,
    k552,
    x548⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
