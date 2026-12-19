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

def select0Log (e : Env) (_a : Args) : List Event := [
    quiet e 268,
    quiet e 272]


theorem runSelect0 (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 268 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (_g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 276 v t ∧
      Segment e u s v t (select0Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (cell a 1) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s268 := s
  have h268 : Ready e a.preset 268 u s268 := h
  have k268 : Held e s268 := keep
  have b268 : s268.mem = s.mem := rfl
  obtain ⟨u272,s272,h272,p268,z268⟩ := writeReg h268 (by decide) (by decide) (addi 11 17 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode268 a.preset _ h268.board) (lantern_store_size.retireAddi _ _ h268.agree h268.board 11 17 0) rfl 11 (by decide)
    (s268.reg 17 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h268.pc,h268.sp,rfl,rfl⟩)
  have x268 : s272.reg 11 = addr (header a) := by rw [z268.value,g17];exact BitVec.add_zero _
  have m268 := z268.mem
  have k272 := k268.put z268 (by unfold Guard;decide)
  have b272 : s272.mem = s.mem := by rw [m268]
  obtain ⟨u276,s276,h276,p272,z272⟩ := writeReg h272 (by decide) (by decide) (addi 11 11 8)
    (by generalize a.preset = pr; cases pr <;> decide) (decode272 a.preset _ h272.board) (lantern_store_size.retireAddi _ _ h272.agree h272.board 11 11 8) rfl 11 (by decide)
    (s272.reg 11 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h272.pc,h272.sp,rfl,rfl⟩)
  have x272 : s276.reg 11 = addr (cell a 1) := by rw [z272.value,x268];exact plusAddr (header a) (8) (cell a 1) (by rfl)
  have m272 := z272.mem
  have k276 := k272.put z272 (by unfold Guard;decide)
  have b276 : s276.mem = s.mem := by rw [m272];exact b272
  exact ⟨_,
    _,
    h276,
    (p268.join p272),
    b276,
    k276,
    (by rw [z272.other 10 (by decide), z268.other 10 (by decide), g10]),
    x272,
    (by rw [z272.other 12 (by decide), z268.other 12 (by decide), g12]),
    (by rw [z272.other 14 (by decide), z268.other 14 (by decide), g14]),
    (by rw [z272.other 15 (by decide), z268.other 15 (by decide), g15]),
    (by rw [z272.other 16 (by decide), z268.other 16 (by decide), g16]),
    (by rw [z272.other 17 (by decide), z268.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
