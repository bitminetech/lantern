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

def mask1Log (e : Env) (_a : Args) : List Event := [
    quiet e 276,
    quiet e 280,
    quiet e 284,
    quiet e 288]


theorem runMask1 (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 276 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if (bits a &&& 6) ≠ 6 then 320 else 292) v t ∧
      Segment e u s v t (mask1Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (src) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s276 := s
  have h276 : Ready e a.preset 276 u s276 := h
  have k276 : Held e s276 := keep
  have b276 : s276.mem = s.mem := rfl
  obtain ⟨u280,s280,h280,p276,z276⟩ := writeReg h276 (by decide) (by decide) (addi 5 16 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode276 a.preset _ h276.board) (lantern_store_size.retireAddi _ _ h276.agree h276.board 5 16 0) rfl 5 (by decide)
    (s276.reg 16 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  have x276 : s280.reg 5 = addr (bits a) := by rw [z276.value,g16];exact BitVec.add_zero _
  have m276 := z276.mem
  have k280 := k276.put z276 (by unfold Guard;decide)
  have b280 : s280.mem = s.mem := by rw [m276]
  obtain ⟨u284,s284,h284,p280,z280⟩ := writeReg h280 (by decide) (by decide) (.Make_instruction_I (.ITYPE (6,.Regidx 5,.Regidx 5,.ANDI)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode280 a.preset _ h280.board) (lantern_validator_room.retireGpr h280.agree h280.board 4 _ 5 _ (exec_ITYPE _ _ (h280.agree.regs.next _) 6 5 5 .ANDI)) rfl 5 (by decide)
    (s280.reg 5 &&& 6) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h280.pc,h280.sp,rfl,rfl⟩)
  have x280 : s284.reg 5 = addr (bits a &&& 6) := by rw [z280.value,x276];exact andAddr (bits a) 6
  have m280 := z280.mem
  have k284 := k280.put z280 (by unfold Guard;decide)
  have b284 : s284.mem = s.mem := by rw [m280];exact b280
  obtain ⟨u288,s288,h288,p284,z284⟩ := writeReg h284 (by decide) (by decide) (addi 6 0 6)
    (by generalize a.preset = pr; cases pr <;> decide) (decode284 a.preset _ h284.board) (lantern_store_size.retireAddi _ _ h284.agree h284.board 6 0 6) rfl 6 (by decide)
    (s284.reg 0 + (6 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h284.pc,h284.sp,rfl,rfl⟩)
  have x284 : s288.reg 6 = addr (6) := by rw [z284.value,show s284.reg 0 = 0 from rfl];rfl
  have m284 := z284.mem
  have k288 := k284.put z284 (by unfold Guard;decide)
  have b288 : s288.mem = s.mem := by rw [m284];exact b284
  obtain ⟨u292,s292,h292,p288,m288,r288⟩ := jump288 h288 ((bits a &&& 6) ≠ 6) (by rw [z284.other 5 (by decide),x280,x284];exact not_congr (sameAddr (show (bits a &&& 6) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 6 < 2^64 by decide)))
  have k292 : Held e s292 := fun d hd ne => (r288 _).trans (k288 d hd ne)
  have b292 : s292.mem = s.mem := by rw [m288];exact b288
  exact ⟨_,
    _,
    h292,
    (((p276.join p280).join p284).join p288),
    b292,
    k292,
    (by rw [r288 10, z284.other 10 (by decide), z280.other 10 (by decide), z276.other 10 (by decide), g10]),
    (by rw [r288 11, z284.other 11 (by decide), z280.other 11 (by decide), z276.other 11 (by decide), g11]),
    (by rw [r288 12, z284.other 12 (by decide), z280.other 12 (by decide), z276.other 12 (by decide), g12]),
    (by rw [r288 14, z284.other 14 (by decide), z280.other 14 (by decide), z276.other 14 (by decide), g14]),
    (by rw [r288 15, z284.other 15 (by decide), z280.other 15 (by decide), z276.other 15 (by decide), g15]),
    (by rw [r288 16, z284.other 16 (by decide), z280.other 16 (by decide), z276.other 16 (by decide), g16]),
    (by rw [r288 17, z284.other 17 (by decide), z280.other 17 (by decide), z276.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
