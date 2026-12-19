import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
def lowerLog (e : Env) (_a : Args) : List Event := [
    quiet e 132]


theorem runLower (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.mode 132 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (cell a (src a idx)))
    (g15 : s.reg 15 = addr (cell a (dst a idx)))
    (g16 : s.reg 16 = addr (bal xs (src a idx)))
    (_g5 : s.reg 5 = addr (effective a idx)) :
    ∃ v t, Ready e a.mode 136 v t ∧
      Segment e u s v t (lowerLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (cell a (src a idx)) ∧
      t.reg 15 = addr (cell a (dst a idx)) ∧
      t.reg 16 = addr (bal xs (src a idx)) ∧
      t.reg 5 = addr (bal xs (src a idx)) := by
  let s132 := s
  have h132 : Ready e a.mode 132 u s132 := h
  have k132 : Held e s132 := keep
  have b132 : s132.mem = s.mem := rfl
  obtain ⟨u136,s136,h136,p132,z132⟩ := writeReg h132 (by decide) (by decide) (addi 5 16 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode132 a.mode _ h132.board) (lantern_store_size.retireAddi _ _ h132.agree h132.board 5 16 0) rfl 5 (by decide)
    (s132.reg 16 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  have x132 : s136.reg 5 = addr (bal xs (src a idx)) := by rw [z132.value,g16];exact BitVec.add_zero _
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : s136.mem = s.mem := by rw [m132]
  exact ⟨_,
    _,
    h136,
    p132,
    b136,
    k136,
    (by rw [z132.other 10 (by decide), g10]),
    (by rw [z132.other 11 (by decide), g11]),
    (by rw [z132.other 12 (by decide), g12]),
    (by rw [z132.other 13 (by decide), g13]),
    (by rw [z132.other 14 (by decide), g14]),
    (by rw [z132.other 28 (by decide), g28]),
    (by rw [z132.other 7 (by decide), g7]),
    (by rw [z132.other 17 (by decide), g17]),
    (by rw [z132.other 15 (by decide), g15]),
    (by rw [z132.other 16 (by decide), g16]),
    x132⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
