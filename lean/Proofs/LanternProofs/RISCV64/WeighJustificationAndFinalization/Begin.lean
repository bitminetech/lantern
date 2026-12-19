import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def beginLog (e : Env) (_a : Args) : List Event := [
    quiet e 228]


theorem runBegin (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 228 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 232 v t ∧
      Segment e u s v t (beginLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (0) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s228 := s
  have h228 : Ready e a.preset 228 u s228 := h
  have k228 : Held e s228 := keep
  have b228 : s228.mem = s.mem := rfl
  obtain ⟨u232,s232,h232,p228,z228⟩ := writeReg h228 (by decide) (by decide) (addi 11 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode228 a.preset _ h228.board) (lantern_store_size.retireAddi _ _ h228.agree h228.board 11 0 0) rfl 11 (by decide)
    (s228.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)
  have x228 : s232.reg 11 = addr (0) := by rw [z228.value,show s228.reg 0 = 0 from rfl];rfl
  have m228 := z228.mem
  have k232 := k228.put z228 (by unfold Guard;decide)
  have b232 : s232.mem = s.mem := by rw [m228]
  exact ⟨_,
    _,
    h232,
    p228,
    b232,
    k232,
    (by rw [z228.other 10 (by decide), g10]),
    x228,
    (by rw [z228.other 12 (by decide), g12]),
    (by rw [z228.other 14 (by decide), g14]),
    (by rw [z228.other 15 (by decide), g15]),
    (by rw [z228.other 16 (by decide), g16]),
    (by rw [z228.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
