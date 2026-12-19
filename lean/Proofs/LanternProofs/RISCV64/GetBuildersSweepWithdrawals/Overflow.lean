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

def overflowLog (e : Env) (_a : Args) : List Event := [
    quiet e 556]


theorem runOverflow (_ha : admitted e m a)
    (h : Ready e a.preset 556 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 560 v t ∧
      Segment e u s v t (overflowLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (4) := by
  let s556 := s
  have h556 : Ready e a.preset 556 u s556 := h
  have k556 : Held e s556 := keep
  have b556 : s556.mem = s.mem := rfl
  obtain ⟨u560,s560,h560,p556,z556⟩ := writeReg h556 (by decide) (by decide) (addi 10 0 4)
    (by generalize a.preset = pr; cases pr <;> decide) (decode556 a.preset _ h556.board) (lantern_store_size.retireAddi _ _ h556.agree h556.board 10 0 4) rfl 10 (by decide)
    (s556.reg 0 + (4 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h556.pc,h556.sp,rfl,rfl⟩)
  have x556 : s560.reg 10 = addr (4) := by rw [z556.value,show s556.reg 0 = 0 from rfl];rfl
  have m556 := z556.mem
  have k560 := k556.put z556 (by unfold Guard;decide)
  have b560 : s560.mem = s.mem := by rw [m556]
  exact ⟨_,
    _,
    h560,
    p556,
    b560,
    k560,
    x556⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
