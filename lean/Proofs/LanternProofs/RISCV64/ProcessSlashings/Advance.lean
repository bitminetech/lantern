import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.RISCV64.ProcessSlashings.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def advanceLog (e : Env) (_a : Args) : List Event := [
    quiet e 348,
    quiet e 352,
    quiet e 356,
    quiet e 360]


theorem runAdvance (_ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e a.mode 348 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000)) :
    ∃ v t, Ready e a.mode 264 v t ∧
      Segment e u s v t (advanceLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a (idx+1)) ∧
      t.reg 14 = addr (a.validators-(idx+1)) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a (idx+1)) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) := by
  let s348 := s
  have h348 : Ready e a.mode 348 u s348 := h
  have k348 : Held e s348 := keep
  have b348 : s348.mem = s.mem := rfl
  obtain ⟨u352,s352,h352,p348,z348⟩ := writeReg h348 (by decide) (by decide) (addi 11 11 128)
    (by generalize a.mode = pr; cases pr <;> decide) (decode348 a.mode _ h348.board) (lantern_store_size.retireAddi _ _ h348.agree h348.board 11 11 128) rfl 11 (by decide)
    (s348.reg 11 + (128 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h348.pc,h348.sp,rfl,rfl⟩)
  have x348 : s352.reg 11 = addr (record a (idx+1)) := by rw [z348.value,g11];exact plusAddr (record a idx) (128) (record a (idx+1)) (by unfold record;omega)
  have m348 := z348.mem
  have k352 := k348.put z348 (by unfold Guard;decide)
  have b352 : s352.mem = s.mem := by rw [m348]
  obtain ⟨u356,s356,h356,p352,z352⟩ := writeReg h352 (by decide) (by decide) (addi 15 15 8)
    (by generalize a.mode = pr; cases pr <;> decide) (decode352 a.mode _ h352.board) (lantern_store_size.retireAddi _ _ h352.agree h352.board 15 15 8) rfl 15 (by decide)
    (s352.reg 15 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h352.pc,h352.sp,rfl,rfl⟩)
  have x352 : s356.reg 15 = addr (cell a (idx+1)) := by rw [z352.value,z348.other 15 (by decide),g15];exact plusAddr (cell a idx) (8) (cell a (idx+1)) (by unfold cell;omega)
  have m352 := z352.mem
  have k356 := k352.put z352 (by unfold Guard;decide)
  have b356 : s356.mem = s.mem := by rw [m352];exact b352
  obtain ⟨u360,s360,h360,p356,z356⟩ := writeReg h356 (by decide) (by decide) (addi 14 14 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode356 a.mode _ h356.board) (lantern_store_size.retireAddi _ _ h356.agree h356.board 14 14 4095) rfl 14 (by decide)
    (s356.reg 14 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h356.pc,h356.sp,rfl,rfl⟩)
  have x356 : s360.reg 14 = addr (a.validators-(idx+1)) := by rw [z356.value,z352.other 14 (by decide),z348.other 14 (by decide),g14];rw [← decLeft hi,BitVec.sub_eq_add_neg];rfl
  have m356 := z356.mem
  have k360 := k356.put z356 (by unfold Guard;decide)
  have b360 : s360.mem = s.mem := by rw [m356];exact b356
  obtain ⟨u364,s364,h364,p360,m360,r360⟩ := jump360 h360
  have k364 : Held e s364 := fun d hd ne => (r360 _).trans (k360 d hd ne)
  have b364 : s364.mem = s.mem := by rw [m360];exact b360
  exact ⟨_,
    _,
    h364,
    (((p348.join p352).join p356).join p360),
    b364,
    k364,
    (by rw [r360 13, z356.other 13 (by decide), z352.other 13 (by decide), z348.other 13 (by decide), g13]),
    (by rw [r360 11, z356.other 11 (by decide), z352.other 11 (by decide), x348]),
    (by rw [r360 14, x356]),
    (by rw [r360 10, z356.other 10 (by decide), z352.other 10 (by decide), z348.other 10 (by decide), g10]),
    (by rw [r360 15, z356.other 15 (by decide), x352]),
    (by rw [r360 16, z356.other 16 (by decide), z352.other 16 (by decide), z348.other 16 (by decide), g16]),
    (by rw [r360 17, z356.other 17 (by decide), z352.other 17 (by decide), z348.other 17 (by decide), g17]),
    (by rw [r360 28, z356.other 28 (by decide), z352.other 28 (by decide), z348.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
