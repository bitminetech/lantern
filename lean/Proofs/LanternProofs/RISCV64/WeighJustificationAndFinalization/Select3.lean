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

def select3Log (e : Env) (_a : Args) : List Event := [
    quiet e 400,
    quiet e 404]


theorem runSelect3 (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 400 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (_g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 408 v t ∧
      Segment e u s v t (select3Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (cell a 6) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s400 := s
  have h400 : Ready e a.preset 400 u s400 := h
  have k400 : Held e s400 := keep
  have b400 : s400.mem = s.mem := rfl
  obtain ⟨u404,s404,h404,p400,z400⟩ := writeReg h400 (by decide) (by decide) (addi 11 17 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode400 a.preset _ h400.board) (lantern_store_size.retireAddi _ _ h400.agree h400.board 11 17 0) rfl 11 (by decide)
    (s400.reg 17 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h400.pc,h400.sp,rfl,rfl⟩)
  have x400 : s404.reg 11 = addr (header a) := by rw [z400.value,g17];exact BitVec.add_zero _
  have m400 := z400.mem
  have k404 := k400.put z400 (by unfold Guard;decide)
  have b404 : s404.mem = s.mem := by rw [m400]
  obtain ⟨u408,s408,h408,p404,z404⟩ := writeReg h404 (by decide) (by decide) (addi 11 11 48)
    (by generalize a.preset = pr; cases pr <;> decide) (decode404 a.preset _ h404.board) (lantern_store_size.retireAddi _ _ h404.agree h404.board 11 11 48) rfl 11 (by decide)
    (s404.reg 11 + (48 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h404.pc,h404.sp,rfl,rfl⟩)
  have x404 : s408.reg 11 = addr (cell a 6) := by rw [z404.value,x400];exact plusAddr (header a) (48) (cell a 6) (by rfl)
  have m404 := z404.mem
  have k408 := k404.put z404 (by unfold Guard;decide)
  have b408 : s408.mem = s.mem := by rw [m404];exact b404
  exact ⟨_,
    _,
    h408,
    (p400.join p404),
    b408,
    k408,
    (by rw [z404.other 10 (by decide), z400.other 10 (by decide), g10]),
    x404,
    (by rw [z404.other 12 (by decide), z400.other 12 (by decide), g12]),
    (by rw [z404.other 14 (by decide), z400.other 14 (by decide), g14]),
    (by rw [z404.other 15 (by decide), z400.other 15 (by decide), g15]),
    (by rw [z404.other 16 (by decide), z400.other 16 (by decide), g16]),
    (by rw [z404.other 17 (by decide), z400.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
