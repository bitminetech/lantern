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

def select1Log (e : Env) (_a : Args) : List Event := [
    quiet e 312,
    quiet e 316]


theorem runSelect1 (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 312 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (_g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 320 v t ∧
      Segment e u s v t (select1Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (cell a 1) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s312 := s
  have h312 : Ready e a.preset 312 u s312 := h
  have k312 : Held e s312 := keep
  have b312 : s312.mem = s.mem := rfl
  obtain ⟨u316,s316,h316,p312,z312⟩ := writeReg h312 (by decide) (by decide) (addi 11 17 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode312 a.preset _ h312.board) (lantern_store_size.retireAddi _ _ h312.agree h312.board 11 17 0) rfl 11 (by decide)
    (s312.reg 17 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h312.pc,h312.sp,rfl,rfl⟩)
  have x312 : s316.reg 11 = addr (header a) := by rw [z312.value,g17];exact BitVec.add_zero _
  have m312 := z312.mem
  have k316 := k312.put z312 (by unfold Guard;decide)
  have b316 : s316.mem = s.mem := by rw [m312]
  obtain ⟨u320,s320,h320,p316,z316⟩ := writeReg h316 (by decide) (by decide) (addi 11 11 8)
    (by generalize a.preset = pr; cases pr <;> decide) (decode316 a.preset _ h316.board) (lantern_store_size.retireAddi _ _ h316.agree h316.board 11 11 8) rfl 11 (by decide)
    (s316.reg 11 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h316.pc,h316.sp,rfl,rfl⟩)
  have x316 : s320.reg 11 = addr (cell a 1) := by rw [z316.value,x312];exact plusAddr (header a) (8) (cell a 1) (by rfl)
  have m316 := z316.mem
  have k320 := k316.put z316 (by unfold Guard;decide)
  have b320 : s320.mem = s.mem := by rw [m316];exact b316
  exact ⟨_,
    _,
    h320,
    (p312.join p316),
    b320,
    k320,
    (by rw [z316.other 10 (by decide), z312.other 10 (by decide), g10]),
    x316,
    (by rw [z316.other 12 (by decide), z312.other 12 (by decide), g12]),
    (by rw [z316.other 14 (by decide), z312.other 14 (by decide), g14]),
    (by rw [z316.other 15 (by decide), z312.other 15 (by decide), g15]),
    (by rw [z316.other 16 (by decide), z312.other 16 (by decide), g16]),
    (by rw [z316.other 17 (by decide), z312.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
