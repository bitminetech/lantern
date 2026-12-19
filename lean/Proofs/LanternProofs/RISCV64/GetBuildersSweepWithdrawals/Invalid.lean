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

def invalidLog (e : Env) (_a : Args) : List Event := [
    quiet e 540]


theorem runInvalid (_ha : admitted e m a)
    (h : Ready e a.preset 540 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 544 v t ∧
      Segment e u s v t (invalidLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (13) := by
  let s540 := s
  have h540 : Ready e a.preset 540 u s540 := h
  have k540 : Held e s540 := keep
  have b540 : s540.mem = s.mem := rfl
  obtain ⟨u544,s544,h544,p540,z540⟩ := writeReg h540 (by decide) (by decide) (addi 10 0 13)
    (by generalize a.preset = pr; cases pr <;> decide) (decode540 a.preset _ h540.board) (lantern_store_size.retireAddi _ _ h540.agree h540.board 10 0 13) rfl 10 (by decide)
    (s540.reg 0 + (13 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h540.pc,h540.sp,rfl,rfl⟩)
  have x540 : s544.reg 10 = addr (13) := by rw [z540.value,show s540.reg 0 = 0 from rfl];rfl
  have m540 := z540.mem
  have k544 := k540.put z540 (by unfold Guard;decide)
  have b544 : s544.mem = s.mem := by rw [m540]
  exact ⟨_,
    _,
    h544,
    p540,
    b544,
    k544,
    x540⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
