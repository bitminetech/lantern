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

def invalidLog (e : Env) (_a : Args) : List Event := [
    quiet e 628]


theorem runInvalid (_ha : admitted e m a)
    (h : Ready e a.mode 628 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.mode 632 v t ∧
      Segment e u s v t (invalidLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (13) := by
  let s628 := s
  have h628 : Ready e a.mode 628 u s628 := h
  have k628 : Held e s628 := keep
  have b628 : s628.mem = s.mem := rfl
  obtain ⟨u632,s632,h632,p628,z628⟩ := writeReg h628 (by decide) (by decide) (addi 10 0 13)
    (by generalize a.mode = pr; cases pr <;> decide) (decode628 a.mode _ h628.board) (lantern_store_size.retireAddi _ _ h628.agree h628.board 10 0 13) rfl 10 (by decide)
    (s628.reg 0 + (13 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h628.pc,h628.sp,rfl,rfl⟩)
  have x628 : s632.reg 10 = addr (13) := by rw [z628.value,show s628.reg 0 = 0 from rfl];rfl
  have m628 := z628.mem
  have k632 := k628.put z628 (by unfold Guard;decide)
  have b632 : s632.mem = s.mem := by rw [m628]
  exact ⟨_,
    _,
    h632,
    p628,
    b632,
    k632,
    x628⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
