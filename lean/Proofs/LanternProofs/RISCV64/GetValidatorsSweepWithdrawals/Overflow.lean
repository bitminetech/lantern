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

def overflowLog (e : Env) (_a : Args) : List Event := [
    quiet e 644]


theorem runOverflow (_ha : admitted e m a)
    (h : Ready e a.mode 644 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.mode 648 v t ∧
      Segment e u s v t (overflowLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (4) := by
  let s644 := s
  have h644 : Ready e a.mode 644 u s644 := h
  have k644 : Held e s644 := keep
  have b644 : s644.mem = s.mem := rfl
  obtain ⟨u648,s648,h648,p644,z644⟩ := writeReg h644 (by decide) (by decide) (addi 10 0 4)
    (by generalize a.mode = pr; cases pr <;> decide) (decode644 a.mode _ h644.board) (lantern_store_size.retireAddi _ _ h644.agree h644.board 10 0 4) rfl 10 (by decide)
    (s644.reg 0 + (4 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h644.pc,h644.sp,rfl,rfl⟩)
  have x644 : s648.reg 10 = addr (4) := by rw [z644.value,show s644.reg 0 = 0 from rfl];rfl
  have m644 := z644.mem
  have k648 := k644.put z644 (by unfold Guard;decide)
  have b648 : s648.mem = s.mem := by rw [m644]
  exact ⟨_,
    _,
    h648,
    p644,
    b648,
    k648,
    x644⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
