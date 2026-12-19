import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetPendingPartialWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}

open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)

def shortLog (e : Env) (_a : Args) : List Event := [
    quiet e 596]


theorem runShort (_ha : admitted e m a)
    (h : Ready e a.mode 596 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.mode 600 v t ∧
      Segment e u s v t (shortLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (1) := by
  let s596 := s
  have h596 : Ready e a.mode 596 u s596 := h
  have k596 : Held e s596 := keep
  have b596 : s596.mem = s.mem := rfl
  obtain ⟨u600,s600,h600,p596,z596⟩ := writeReg h596 (by decide) (by decide) (addi 10 0 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode596 a.mode _ h596.board) (lantern_store_size.retireAddi _ _ h596.agree h596.board 10 0 1) rfl 10 (by decide)
    (s596.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h596.pc,h596.sp,rfl,rfl⟩)
  have x596 : s600.reg 10 = addr (1) := by rw [z596.value,show s596.reg 0 = 0 from rfl];rfl
  have m596 := z596.mem
  have k600 := k596.put z596 (by unfold Guard;decide)
  have b600 : s600.mem = s.mem := by rw [m596]
  exact ⟨_,
    _,
    h600,
    p596,
    b600,
    k600,
    x596⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
