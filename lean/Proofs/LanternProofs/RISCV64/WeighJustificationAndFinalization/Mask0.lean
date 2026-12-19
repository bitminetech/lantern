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

def mask0Log (e : Env) (_a : Args) : List Event := [
    quiet e 232,
    quiet e 236,
    quiet e 240,
    quiet e 244]


theorem runMask0 (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 232 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if (bits a &&& 14) ≠ 14 then 276 else 248) v t ∧
      Segment e u s v t (mask0Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (src) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s232 := s
  have h232 : Ready e a.preset 232 u s232 := h
  have k232 : Held e s232 := keep
  have b232 : s232.mem = s.mem := rfl
  obtain ⟨u236,s236,h236,p232,z232⟩ := writeReg h232 (by decide) (by decide) (addi 5 16 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode232 a.preset _ h232.board) (lantern_store_size.retireAddi _ _ h232.agree h232.board 5 16 0) rfl 5 (by decide)
    (s232.reg 16 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h232.pc,h232.sp,rfl,rfl⟩)
  have x232 : s236.reg 5 = addr (bits a) := by rw [z232.value,g16];exact BitVec.add_zero _
  have m232 := z232.mem
  have k236 := k232.put z232 (by unfold Guard;decide)
  have b236 : s236.mem = s.mem := by rw [m232]
  obtain ⟨u240,s240,h240,p236,z236⟩ := writeReg h236 (by decide) (by decide) (.Make_instruction_I (.ITYPE (14,.Regidx 5,.Regidx 5,.ANDI)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode236 a.preset _ h236.board) (lantern_validator_room.retireGpr h236.agree h236.board 4 _ 5 _ (exec_ITYPE _ _ (h236.agree.regs.next _) 14 5 5 .ANDI)) rfl 5 (by decide)
    (s236.reg 5 &&& 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  have x236 : s240.reg 5 = addr (bits a &&& 14) := by rw [z236.value,x232];exact andAddr (bits a) 14
  have m236 := z236.mem
  have k240 := k236.put z236 (by unfold Guard;decide)
  have b240 : s240.mem = s.mem := by rw [m236];exact b236
  obtain ⟨u244,s244,h244,p240,z240⟩ := writeReg h240 (by decide) (by decide) (addi 6 0 14)
    (by generalize a.preset = pr; cases pr <;> decide) (decode240 a.preset _ h240.board) (lantern_store_size.retireAddi _ _ h240.agree h240.board 6 0 14) rfl 6 (by decide)
    (s240.reg 0 + (14 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h240.pc,h240.sp,rfl,rfl⟩)
  have x240 : s244.reg 6 = addr (14) := by rw [z240.value,show s240.reg 0 = 0 from rfl];rfl
  have m240 := z240.mem
  have k244 := k240.put z240 (by unfold Guard;decide)
  have b244 : s244.mem = s.mem := by rw [m240];exact b240
  obtain ⟨u248,s248,h248,p244,m244,r244⟩ := jump244 h244 ((bits a &&& 14) ≠ 14) (by rw [z240.other 5 (by decide),x236,x240];exact not_congr (sameAddr (show (bits a &&& 14) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 14 < 2^64 by decide)))
  have k248 : Held e s248 := fun d hd ne => (r244 _).trans (k244 d hd ne)
  have b248 : s248.mem = s.mem := by rw [m244];exact b244
  exact ⟨_,
    _,
    h248,
    (((p232.join p236).join p240).join p244),
    b248,
    k248,
    (by rw [r244 10, z240.other 10 (by decide), z236.other 10 (by decide), z232.other 10 (by decide), g10]),
    (by rw [r244 11, z240.other 11 (by decide), z236.other 11 (by decide), z232.other 11 (by decide), g11]),
    (by rw [r244 12, z240.other 12 (by decide), z236.other 12 (by decide), z232.other 12 (by decide), g12]),
    (by rw [r244 14, z240.other 14 (by decide), z236.other 14 (by decide), z232.other 14 (by decide), g14]),
    (by rw [r244 15, z240.other 15 (by decide), z236.other 15 (by decide), z232.other 15 (by decide), g15]),
    (by rw [r244 16, z240.other 16 (by decide), z236.other 16 (by decide), z232.other 16 (by decide), g16]),
    (by rw [r244 17, z240.other 17 (by decide), z236.other 17 (by decide), z232.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
