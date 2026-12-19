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

def mask2Log (e : Env) (_a : Args) : List Event := [
    quiet e 320,
    quiet e 324,
    quiet e 328,
    quiet e 332]


theorem runMask2 (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 320 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if (bits a &&& 7) ≠ 7 then 364 else 336) v t ∧
      Segment e u s v t (mask2Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (src) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s320 := s
  have h320 : Ready e a.preset 320 u s320 := h
  have k320 : Held e s320 := keep
  have b320 : s320.mem = s.mem := rfl
  obtain ⟨u324,s324,h324,p320,z320⟩ := writeReg h320 (by decide) (by decide) (addi 5 16 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode320 a.preset _ h320.board) (lantern_store_size.retireAddi _ _ h320.agree h320.board 5 16 0) rfl 5 (by decide)
    (s320.reg 16 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h320.pc,h320.sp,rfl,rfl⟩)
  have x320 : s324.reg 5 = addr (bits a) := by rw [z320.value,g16];exact BitVec.add_zero _
  have m320 := z320.mem
  have k324 := k320.put z320 (by unfold Guard;decide)
  have b324 : s324.mem = s.mem := by rw [m320]
  obtain ⟨u328,s328,h328,p324,z324⟩ := writeReg h324 (by decide) (by decide) (.Make_instruction_I (.ITYPE (7,.Regidx 5,.Regidx 5,.ANDI)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode324 a.preset _ h324.board) (lantern_validator_room.retireGpr h324.agree h324.board 4 _ 5 _ (exec_ITYPE _ _ (h324.agree.regs.next _) 7 5 5 .ANDI)) rfl 5 (by decide)
    (s324.reg 5 &&& 7) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h324.pc,h324.sp,rfl,rfl⟩)
  have x324 : s328.reg 5 = addr (bits a &&& 7) := by rw [z324.value,x320];exact andAddr (bits a) 7
  have m324 := z324.mem
  have k328 := k324.put z324 (by unfold Guard;decide)
  have b328 : s328.mem = s.mem := by rw [m324];exact b324
  obtain ⟨u332,s332,h332,p328,z328⟩ := writeReg h328 (by decide) (by decide) (addi 6 0 7)
    (by generalize a.preset = pr; cases pr <;> decide) (decode328 a.preset _ h328.board) (lantern_store_size.retireAddi _ _ h328.agree h328.board 6 0 7) rfl 6 (by decide)
    (s328.reg 0 + (7 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h328.pc,h328.sp,rfl,rfl⟩)
  have x328 : s332.reg 6 = addr (7) := by rw [z328.value,show s328.reg 0 = 0 from rfl];rfl
  have m328 := z328.mem
  have k332 := k328.put z328 (by unfold Guard;decide)
  have b332 : s332.mem = s.mem := by rw [m328];exact b328
  obtain ⟨u336,s336,h336,p332,m332,r332⟩ := jump332 h332 ((bits a &&& 7) ≠ 7) (by rw [z328.other 5 (by decide),x324,x328];exact not_congr (sameAddr (show (bits a &&& 7) < 2^64 by exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (show 7 < 2^64 by decide)))
  have k336 : Held e s336 := fun d hd ne => (r332 _).trans (k332 d hd ne)
  have b336 : s336.mem = s.mem := by rw [m332];exact b332
  exact ⟨_,
    _,
    h336,
    (((p320.join p324).join p328).join p332),
    b336,
    k336,
    (by rw [r332 10, z328.other 10 (by decide), z324.other 10 (by decide), z320.other 10 (by decide), g10]),
    (by rw [r332 11, z328.other 11 (by decide), z324.other 11 (by decide), z320.other 11 (by decide), g11]),
    (by rw [r332 12, z328.other 12 (by decide), z324.other 12 (by decide), z320.other 12 (by decide), g12]),
    (by rw [r332 14, z328.other 14 (by decide), z324.other 14 (by decide), z320.other 14 (by decide), g14]),
    (by rw [r332 15, z328.other 15 (by decide), z324.other 15 (by decide), z320.other 15 (by decide), g15]),
    (by rw [r332 16, z328.other 16 (by decide), z324.other 16 (by decide), z320.other 16 (by decide), g16]),
    (by rw [r332 17, z328.other 17 (by decide), z324.other 17 (by decide), z320.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
