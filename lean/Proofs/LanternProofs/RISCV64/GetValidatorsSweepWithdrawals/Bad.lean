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

def badLog (e : Env) (_a : Args) : List Event := [
    quiet e 636]


theorem runBad (_ha : admitted e m a)
    (h : Ready e a.mode 636 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.mode 640 v t ∧
      Segment e u s v t (badLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (31) := by
  let s636 := s
  have h636 : Ready e a.mode 636 u s636 := h
  have k636 : Held e s636 := keep
  have b636 : s636.mem = s.mem := rfl
  obtain ⟨u640,s640,h640,p636,z636⟩ := writeReg h636 (by decide) (by decide) (addi 10 0 31)
    (by generalize a.mode = pr; cases pr <;> decide) (decode636 a.mode _ h636.board) (lantern_store_size.retireAddi _ _ h636.agree h636.board 10 0 31) rfl 10 (by decide)
    (s636.reg 0 + (31 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h636.pc,h636.sp,rfl,rfl⟩)
  have x636 : s640.reg 10 = addr (31) := by rw [z636.value,show s636.reg 0 = 0 from rfl];rfl
  have m636 := z636.mem
  have k640 := k636.put z636 (by unfold Guard;decide)
  have b640 : s640.mem = s.mem := by rw [m636]
  exact ⟨_,
    _,
    h640,
    p636,
    b640,
    k640,
    x636⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
