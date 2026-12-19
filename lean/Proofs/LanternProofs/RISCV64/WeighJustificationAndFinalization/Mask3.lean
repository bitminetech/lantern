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

def mask3Log (e : Env) (_a : Args) : List Event := [
    quiet e 364,
    quiet e 368,
    quiet e 372,
    quiet e 376]


theorem runMask3 (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 364 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if (bits a &&& 3) ≠ 3 then 408 else 380) v t ∧
      Segment e u s v t (mask3Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (src) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s364 := s
  have h364 : Ready e a.preset 364 u s364 := h
  have k364 : Held e s364 := keep
  have b364 : s364.mem = s.mem := rfl
  obtain ⟨u368,s368,h368,p364,z364⟩ := writeReg h364 (by decide) (by decide) (addi 5 16 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode364 a.preset _ h364.board) (lantern_store_size.retireAddi _ _ h364.agree h364.board 5 16 0) rfl 5 (by decide)
    (s364.reg 16 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h364.pc,h364.sp,rfl,rfl⟩)
  have x364 : s368.reg 5 = addr (bits a) := by rw [z364.value,g16];exact BitVec.add_zero _
  have m364 := z364.mem
  have k368 := k364.put z364 (by unfold Guard;decide)
  have b368 : s368.mem = s.mem := by rw [m364]
  obtain ⟨u372,s372,h372,p368,z368⟩ := writeReg h368 (by decide) (by decide) (.Make_instruction_I (.ITYPE (3,.Regidx 5,.Regidx 5,.ANDI)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode368 a.preset _ h368.board) (lantern_validator_room.retireGpr h368.agree h368.board 4 _ 5 _ (exec_ITYPE _ _ (h368.agree.regs.next _) 3 5 5 .ANDI)) rfl 5 (by decide)
    (s368.reg 5 &&& 3) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h368.pc,h368.sp,rfl,rfl⟩)
  have x368 : s372.reg 5 = addr (bits a &&& 3) := by rw [z368.value,x364];exact andAddr (bits a) 3
  have m368 := z368.mem
  have k372 := k368.put z368 (by unfold Guard;decide)
  have b372 : s372.mem = s.mem := by rw [m368];exact b368
  obtain ⟨u376,s376,h376,p372,z372⟩ := writeReg h372 (by decide) (by decide) (addi 6 0 3)
    (by generalize a.preset = pr; cases pr <;> decide) (decode372 a.preset _ h372.board) (lantern_store_size.retireAddi _ _ h372.agree h372.board 6 0 3) rfl 6 (by decide)
    (s372.reg 0 + (3 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h372.pc,h372.sp,rfl,rfl⟩)
  have x372 : s376.reg 6 = addr (3) := by rw [z372.value,show s372.reg 0 = 0 from rfl];rfl
  have m372 := z372.mem
  have k376 := k372.put z372 (by unfold Guard;decide)
  have b376 : s376.mem = s.mem := by rw [m372];exact b372
  obtain ⟨u380,s380,h380,p376,m376,r376⟩ := jump376 h376 ((bits a &&& 3) ≠ 3) (by rw [z372.other 5 (by decide),x368,x372];exact not_congr (sameAddr (show (bits a &&& 3) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 3 < 2^64 by decide)))
  have k380 : Held e s380 := fun d hd ne => (r376 _).trans (k376 d hd ne)
  have b380 : s380.mem = s.mem := by rw [m376];exact b376
  exact ⟨_,
    _,
    h380,
    (((p364.join p368).join p372).join p376),
    b380,
    k380,
    (by rw [r376 10, z372.other 10 (by decide), z368.other 10 (by decide), z364.other 10 (by decide), g10]),
    (by rw [r376 11, z372.other 11 (by decide), z368.other 11 (by decide), z364.other 11 (by decide), g11]),
    (by rw [r376 12, z372.other 12 (by decide), z368.other 12 (by decide), z364.other 12 (by decide), g12]),
    (by rw [r376 14, z372.other 14 (by decide), z368.other 14 (by decide), z364.other 14 (by decide), g14]),
    (by rw [r376 15, z372.other 15 (by decide), z368.other 15 (by decide), z364.other 15 (by decide), g15]),
    (by rw [r376 16, z372.other 16 (by decide), z368.other 16 (by decide), z364.other 16 (by decide), g16]),
    (by rw [r376 17, z372.other 17 (by decide), z368.other 17 (by decide), z364.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
