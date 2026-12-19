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

def markpreviousLog (e : Env) (_a : Args) : List Event := [
    quiet e 136,
    quiet e 140]


theorem runMarkPrevious (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 136 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (previous a))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (shifted a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 144 v t ∧
      Segment e u s v t (markpreviousLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr ((a.total.toNat+a.total.toNat)) ∧
      t.reg 12 = addr (previous a+1) ∧
      t.reg 13 = addr (a.currPtr) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (shifted a ||| 2) ∧
      t.reg 17 = addr (header a) := by
  let s136 := s
  have h136 : Ready e a.preset 136 u s136 := h
  have k136 : Held e s136 := keep
  have b136 : s136.mem = s.mem := rfl
  obtain ⟨u140,s140,h140,p136,z136⟩ := writeReg h136 (by decide) (by decide) (addi 12 12 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode136 a.preset _ h136.board) (lantern_store_size.retireAddi _ _ h136.agree h136.board 12 12 1) rfl 12 (by decide)
    (s136.reg 12 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
  have x136 : s140.reg 12 = addr (previous a+1) := by rw [z136.value,g12];exact plusAddr (previous a) (1) (previous a+1) (by rfl)
  have m136 := z136.mem
  have k140 := k136.put z136 (by unfold Guard;decide)
  have b140 : s140.mem = s.mem := by rw [m136]
  obtain ⟨u144,s144,h144,p140,z140⟩ := writeReg h140 (by decide) (by decide) (.Make_instruction_I (.ITYPE (2,.Regidx 16,.Regidx 16,.ORI)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode140 a.preset _ h140.board) (lantern_validator_room.retireGpr h140.agree h140.board 4 _ 16 _ (exec_ITYPE _ _ (h140.agree.regs.next _) 2 16 16 .ORI)) rfl 16 (by decide)
    (s140.reg 16 ||| 2) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  have x140 : s144.reg 16 = addr (shifted a ||| 2) := by rw [z140.value,z136.other 16 (by decide),g16];exact orAddr (shifted a) 2
  have m140 := z140.mem
  have k144 := k140.put z140 (by unfold Guard;decide)
  have b144 : s144.mem = s.mem := by rw [m140];exact b140
  exact ⟨_,
    _,
    h144,
    (p136.join p140),
    b144,
    k144,
    (by rw [z140.other 10 (by decide), z136.other 10 (by decide), g10]),
    (by rw [z140.other 11 (by decide), z136.other 11 (by decide), g11]),
    (by rw [z140.other 12 (by decide), x136]),
    (by rw [z140.other 13 (by decide), z136.other 13 (by decide), g13]),
    (by rw [z140.other 14 (by decide), z136.other 14 (by decide), g14]),
    (by rw [z140.other 15 (by decide), z136.other 15 (by decide), g15]),
    x140,
    (by rw [z140.other 17 (by decide), z136.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
