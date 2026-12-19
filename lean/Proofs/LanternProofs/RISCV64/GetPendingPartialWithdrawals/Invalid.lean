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

def invalidLog (e : Env) (_a : Args) : List Event := [
    quiet e 604]


theorem runInvalid (_ha : admitted e m a)
    (h : Ready e a.mode 604 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.mode 608 v t ∧
      Segment e u s v t (invalidLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (13) := by
  let s604 := s
  have h604 : Ready e a.mode 604 u s604 := h
  have k604 : Held e s604 := keep
  have b604 : s604.mem = s.mem := rfl
  obtain ⟨u608,s608,h608,p604,z604⟩ := writeReg h604 (by decide) (by decide) (addi 10 0 13)
    (by generalize a.mode = pr; cases pr <;> decide) (decode604 a.mode _ h604.board) (lantern_store_size.retireAddi _ _ h604.agree h604.board 10 0 13) rfl 10 (by decide)
    (s604.reg 0 + (13 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h604.pc,h604.sp,rfl,rfl⟩)
  have x604 : s608.reg 10 = addr (13) := by rw [z604.value,show s604.reg 0 = 0 from rfl];rfl
  have m604 := z604.mem
  have k608 := k604.put z604 (by unfold Guard;decide)
  have b608 : s608.mem = s.mem := by rw [m604]
  exact ⟨_,
    _,
    h608,
    p604,
    b608,
    k608,
    x604⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
