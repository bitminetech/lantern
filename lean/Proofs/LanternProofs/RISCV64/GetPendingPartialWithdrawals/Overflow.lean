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

def overflowLog (e : Env) (_a : Args) : List Event := [
    quiet e 620]


theorem runOverflow (_ha : admitted e m a)
    (h : Ready e a.mode 620 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.mode 624 v t ∧
      Segment e u s v t (overflowLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (4) := by
  let s620 := s
  have h620 : Ready e a.mode 620 u s620 := h
  have k620 : Held e s620 := keep
  have b620 : s620.mem = s.mem := rfl
  obtain ⟨u624,s624,h624,p620,z620⟩ := writeReg h620 (by decide) (by decide) (addi 10 0 4)
    (by generalize a.mode = pr; cases pr <;> decide) (decode620 a.mode _ h620.board) (lantern_store_size.retireAddi _ _ h620.agree h620.board 10 0 4) rfl 10 (by decide)
    (s620.reg 0 + (4 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h620.pc,h620.sp,rfl,rfl⟩)
  have x620 : s624.reg 10 = addr (4) := by rw [z620.value,show s620.reg 0 = 0 from rfl];rfl
  have m620 := z620.mem
  have k624 := k620.put z620 (by unfold Guard;decide)
  have b624 : s624.mem = s.mem := by rw [m620]
  exact ⟨_,
    _,
    h624,
    p620,
    b624,
    k624,
    x620⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
