import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def shortLog (e : Env) (_a : Args) : List Event := [
    quiet e 284]


theorem runShort (_ha : admitted e m a)
    (h : Ready e a.preset 284 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 288 v t ∧
      Segment e u s v t (shortLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (1) := by
  let s284 := s
  have h284 : Ready e a.preset 284 u s284 := h
  have k284 : Held e s284 := keep
  have b284 : s284.mem = s.mem := rfl
  obtain ⟨u288,s288,h288,p284,z284⟩ := writeReg h284 (by decide) (by decide) (addi 10 0 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode284 a.preset _ h284.board) (lantern_store_size.retireAddi _ _ h284.agree h284.board 10 0 1) rfl 10 (by decide)
    (s284.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h284.pc,h284.sp,rfl,rfl⟩)
  have x284 : s288.reg 10 = addr (1) := by rw [z284.value,show s284.reg 0 = 0 from rfl];rfl
  have m284 := z284.mem
  have k288 := k284.put z284 (by unfold Guard;decide)
  have b288 : s288.mem = s.mem := by rw [m284]
  exact ⟨_,
    _,
    h288,
    p284,
    b288,
    k288,
    x284⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
