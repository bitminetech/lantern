import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def failLog (e : Env) (_a : Args) : List Event := [
    quiet e 364]


theorem runFail (_ha : admitted e m a)
    (h : Ready e a.preset 364 u s) (orig : s.mem = m)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 368 v t ∧
      Segment e u s v t (failLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (1) := by
  let s364 := s
  have h364 : Ready e a.preset 364 u s364 := h
  have k364 : Held e s364 := keep
  have b364 : s364.mem = m := orig
  obtain ⟨u368,s368,h368,p364,z364⟩ := writeReg h364 (by decide) (by decide) (addi 10 0 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode364 a.preset _ h364.board) (lantern_store_size.retireAddi _ _ h364.agree h364.board 10 0 1) rfl 10 (by decide)
    (s364.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h364.pc,h364.sp,rfl,rfl⟩)
  have x364 : s368.reg 10 = addr (1) := by rw [z364.value];rfl
  have m364 := z364.mem
  have k368 := k364.put z364 (by unfold Guard;decide)
  have b368 : s368.mem = m := by rw [m364];exact b364
  exact ⟨_,
    _,
    h368,
    p364,
    b368,
    k368,
    x364⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
