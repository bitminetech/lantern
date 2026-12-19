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

def backLog (e : Env) (_a : Args) : List Event := [
    quiet e 96]


theorem runBack (_ha : admitted e m a) (_he : Entry m a)
    (_ok : current a ≠ 0)
    (h : Ready e a.preset 96 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (current a))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (shifted a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 100 v t ∧
      Segment e u s v t (backLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr ((a.total.toNat+a.total.toNat)) ∧
      t.reg 12 = addr (previous a) ∧
      t.reg 13 = addr (a.currPtr) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (shifted a) ∧
      t.reg 17 = addr (header a) := by
  let s96 := s
  have h96 : Ready e a.preset 96 u s96 := h
  have k96 : Held e s96 := keep
  have b96 : s96.mem = s.mem := rfl
  obtain ⟨u100,s100,h100,p96,z96⟩ := writeReg h96 (by decide) (by decide) (addi 12 12 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode96 a.preset _ h96.board) (lantern_store_size.retireAddi _ _ h96.agree h96.board 12 12 4095) rfl 12 (by decide)
    (s96.reg 12 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  have x96 : s100.reg 12 = addr (previous a) := by rw [z96.value,g12];unfold previous;rw [← addrDiff (by omega : 1 ≤ current a),BitVec.sub_eq_add_neg];rfl
  have m96 := z96.mem
  have k100 := k96.put z96 (by unfold Guard;decide)
  have b100 : s100.mem = s.mem := by rw [m96]
  exact ⟨_,
    _,
    h100,
    p96,
    b100,
    k100,
    (by rw [z96.other 10 (by decide), g10]),
    (by rw [z96.other 11 (by decide), g11]),
    x96,
    (by rw [z96.other 13 (by decide), g13]),
    (by rw [z96.other 14 (by decide), g14]),
    (by rw [z96.other 15 (by decide), g15]),
    (by rw [z96.other 16 (by decide), g16]),
    (by rw [z96.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
