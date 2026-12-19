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

def doneLog (e : Env) (_a : Args) : List Event := [
    quiet e 588]


theorem runDone (_ha : admitted e m a)
    (h : Ready e a.mode 588 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.mode 592 v t ∧
      Segment e u s v t (doneLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s588 := s
  have h588 : Ready e a.mode 588 u s588 := h
  have k588 : Held e s588 := keep
  have b588 : s588.mem = s.mem := rfl
  obtain ⟨u592,s592,h592,p588,z588⟩ := writeReg h588 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode588 a.mode _ h588.board) (lantern_store_size.retireAddi _ _ h588.agree h588.board 10 0 0) rfl 10 (by decide)
    (s588.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h588.pc,h588.sp,rfl,rfl⟩)
  have x588 : s592.reg 10 = addr (0) := by rw [z588.value,show s588.reg 0 = 0 from rfl];rfl
  have m588 := z588.mem
  have k592 := k588.put z588 (by unfold Guard;decide)
  have b592 : s592.mem = s.mem := by rw [m588]
  exact ⟨_,
    _,
    h592,
    p588,
    b592,
    k592,
    x588⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
