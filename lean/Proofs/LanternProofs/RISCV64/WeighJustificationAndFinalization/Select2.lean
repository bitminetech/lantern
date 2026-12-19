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

def select2Log (e : Env) (_a : Args) : List Event := [
    quiet e 356,
    quiet e 360]


theorem runSelect2 (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 356 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (_g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 364 v t ∧
      Segment e u s v t (select2Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (cell a 6) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s356 := s
  have h356 : Ready e a.preset 356 u s356 := h
  have k356 : Held e s356 := keep
  have b356 : s356.mem = s.mem := rfl
  obtain ⟨u360,s360,h360,p356,z356⟩ := writeReg h356 (by decide) (by decide) (addi 11 17 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode356 a.preset _ h356.board) (lantern_store_size.retireAddi _ _ h356.agree h356.board 11 17 0) rfl 11 (by decide)
    (s356.reg 17 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h356.pc,h356.sp,rfl,rfl⟩)
  have x356 : s360.reg 11 = addr (header a) := by rw [z356.value,g17];exact BitVec.add_zero _
  have m356 := z356.mem
  have k360 := k356.put z356 (by unfold Guard;decide)
  have b360 : s360.mem = s.mem := by rw [m356]
  obtain ⟨u364,s364,h364,p360,z360⟩ := writeReg h360 (by decide) (by decide) (addi 11 11 48)
    (by generalize a.preset = pr; cases pr <;> decide) (decode360 a.preset _ h360.board) (lantern_store_size.retireAddi _ _ h360.agree h360.board 11 11 48) rfl 11 (by decide)
    (s360.reg 11 + (48 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h360.pc,h360.sp,rfl,rfl⟩)
  have x360 : s364.reg 11 = addr (cell a 6) := by rw [z360.value,x356];exact plusAddr (header a) (48) (cell a 6) (by rfl)
  have m360 := z360.mem
  have k364 := k360.put z360 (by unfold Guard;decide)
  have b364 : s364.mem = s.mem := by rw [m360];exact b360
  exact ⟨_,
    _,
    h364,
    (p356.join p360),
    b364,
    k364,
    (by rw [z360.other 10 (by decide), z356.other 10 (by decide), g10]),
    x360,
    (by rw [z360.other 12 (by decide), z356.other 12 (by decide), g12]),
    (by rw [z360.other 14 (by decide), z356.other 14 (by decide), g14]),
    (by rw [z360.other 15 (by decide), z356.other 15 (by decide), g15]),
    (by rw [z360.other 16 (by decide), z356.other 16 (by decide), g16]),
    (by rw [z360.other 17 (by decide), z356.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
