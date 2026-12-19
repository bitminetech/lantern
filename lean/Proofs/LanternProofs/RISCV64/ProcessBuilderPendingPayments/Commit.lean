import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def commitLog (e : Env) (_a : Args) : List Event := [
    quiet e 140]


theorem runCommit (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 140 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (entryAt a a.count))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g11 : s.reg 11 = addr (record a idx))
    (g12 : s.reg 12 = addr (current a))
    (_g17 : s.reg 17 = addr (acc))
    (g6 : s.reg 6 = addr (acc+(a.effective idx).toNat)) :
    ∃ v t, Ready e a.preset 144 v t ∧
      Segment e u s v t (commitLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (entryAt a a.count) ∧
      t.reg 16 = addr (a.count) ∧
      t.reg 28 = addr (header a) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 17 = addr (acc+(a.effective idx).toNat) := by
  let s140 := s
  have h140 : Ready e a.preset 140 u s140 := h
  have k140 : Held e s140 := keep
  have b140 : s140.mem = s.mem := rfl
  obtain ⟨u144,s144,h144,p140,z140⟩ := writeReg h140 (by decide) (by decide) (addi 17 6 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode140 a.preset _ h140.board) (lantern_store_size.retireAddi _ _ h140.agree h140.board 17 6 0) rfl 17 (by decide)
    (s140.reg 6 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  have x140 : s144.reg 17 = addr (acc+(a.effective idx).toNat) := by rw [z140.value,g6];exact BitVec.add_zero _
  have m140 := z140.mem
  have k144 := k140.put z140 (by unfold Guard;decide)
  have b144 : s144.mem = s.mem := by rw [m140]
  exact ⟨_,
    _,
    h144,
    p140,
    b144,
    k144,
    (by rw [z140.other 10 (by decide), g10]),
    (by rw [z140.other 13 (by decide), g13]),
    (by rw [z140.other 15 (by decide), g15]),
    (by rw [z140.other 16 (by decide), g16]),
    (by rw [z140.other 28 (by decide), g28]),
    (by rw [z140.other 14 (by decide), g14]),
    (by rw [z140.other 11 (by decide), g11]),
    (by rw [z140.other 12 (by decide), g12]),
    x140⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
