import LanternProofs.OnTickCalc
import LanternProofs.RISCV64.OnTick.Basic
noncomputable section
namespace Lantern.Proofs.RISCV64.OnTick

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.OnTick
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.OnTick

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def goodLog (e : Env) (_a : Args) := [quiet e 176]

theorem runGood (_ha : admitted e m a) (_he : Entry m a) (w : Words)
    (h : Ready e a.preset 176 u s) (bank : Bank m a s.mem (w))
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 180 v t ∧
      Segment e u s v t (goodLog e a) ∧
      Bank m a t.mem (w) ∧
      Held e t ∧
      t.reg 10 = addr 0 := by
  let s176 := s
  have h176 : Ready e a.preset 176 u s176 := h
  have k176 : Held e s176 := keep
  have b176 : Bank m a s176.mem (w) := bank
  obtain ⟨u180,s180,h180,p176,z176⟩ := writeReg h176 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode176 a.preset _ h176.board) (lantern_store_size.retireAddi _ _ h176.agree h176.board 10 0 0) rfl 10 (by decide)
    (s176.reg 0 + 0#64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  have x176 : s180.reg 10 = addr 0 := by rw [z176.value];simp [CPU.reg,addr]
  have m176 := z176.mem
  have k180 := k176.put z176 (by unfold Guard;decide)
  have b180 : Bank m a s180.mem (w) := by rw [m176]; exact b176
  exact ⟨_,
    _,
    h180,
    p176,
    b180,
    k180,
    x176⟩

end Lantern.Proofs.RISCV64.OnTick
