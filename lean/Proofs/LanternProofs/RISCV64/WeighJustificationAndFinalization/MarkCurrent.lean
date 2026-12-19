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

def markcurrentLog (e : Env) (_a : Args) : List Event := [
    quiet e 220,
    quiet e 224]


theorem runMarkCurrent (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 220 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (current a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 228 v t ∧
      Segment e u s v t (markcurrentLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (current a+1) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (before a ||| 1) ∧
      t.reg 17 = addr (header a) := by
  let s220 := s
  have h220 : Ready e a.preset 220 u s220 := h
  have k220 : Held e s220 := keep
  have b220 : s220.mem = s.mem := rfl
  obtain ⟨u224,s224,h224,p220,z220⟩ := writeReg h220 (by decide) (by decide) (addi 12 12 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode220 a.preset _ h220.board) (lantern_store_size.retireAddi _ _ h220.agree h220.board 12 12 1) rfl 12 (by decide)
    (s220.reg 12 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
  have x220 : s224.reg 12 = addr (current a+1) := by rw [z220.value,g12];exact plusAddr (current a) (1) (current a+1) (by rfl)
  have m220 := z220.mem
  have k224 := k220.put z220 (by unfold Guard;decide)
  have b224 : s224.mem = s.mem := by rw [m220]
  obtain ⟨u228,s228,h228,p224,z224⟩ := writeReg h224 (by decide) (by decide) (.Make_instruction_I (.ITYPE (1,.Regidx 16,.Regidx 16,.ORI)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode224 a.preset _ h224.board) (lantern_validator_room.retireGpr h224.agree h224.board 4 _ 16 _ (exec_ITYPE _ _ (h224.agree.regs.next _) 1 16 16 .ORI)) rfl 16 (by decide)
    (s224.reg 16 ||| 1) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
  have x224 : s228.reg 16 = addr (before a ||| 1) := by rw [z224.value,z220.other 16 (by decide),g16];exact orAddr (before a) 1
  have m224 := z224.mem
  have k228 := k224.put z224 (by unfold Guard;decide)
  have b228 : s228.mem = s.mem := by rw [m224];exact b224
  exact ⟨_,
    _,
    h228,
    (p220.join p224),
    b228,
    k228,
    (by rw [z224.other 10 (by decide), z220.other 10 (by decide), g10]),
    (by rw [z224.other 12 (by decide), x220]),
    (by rw [z224.other 14 (by decide), z220.other 14 (by decide), g14]),
    (by rw [z224.other 15 (by decide), z220.other 15 (by decide), g15]),
    x224,
    (by rw [z224.other 17 (by decide), z220.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
