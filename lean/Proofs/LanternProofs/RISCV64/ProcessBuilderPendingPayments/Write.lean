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
def writeLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 304 true (pay a idx) 8]


theorem runWrite (ha : admitted e m a) (he : Entry m a)
    (_hi : idx < 7*slots a)
    (h : Ready e a.preset 304 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (pay a idx))
    (g11 : s.reg 11 = addr (pay a (7*slots a + idx)))
    (g12 : s.reg 12 = addr (7*slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g5 : s.reg 5 = addr ((a.words (7*slots a + idx)).toNat)) :
    ∃ v t, Ready e a.preset 308 v t ∧
      Segment e u s v t (writeLog e a idx) ∧
      Wrote s.mem t.mem (pay a idx) 8 ((a.words (7*slots a + idx)).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (pay a idx) ∧
      t.reg 11 = addr (pay a (7*slots a + idx)) ∧
      t.reg 12 = addr (7*slots a - idx) ∧
      t.reg 13 = addr (a.out) := by
  let s304 := s
  have h304 : Ready e a.preset 304 u s304 := h
  have k304 : Held e s304 := keep
  have b304 : s304.mem = s.mem := rfl
  obtain ⟨u308,s308,h308,p304,r304,wr304⟩ := storeOutput ha h304 (by decide) (by decide)
    5 10 0 (by generalize a.preset = pr; cases pr <;> decide) (decode304 a.preset _ h304.board)
    (paySpan he (i:=idx) (by omega)).fit ((paySpan he (i:=idx) (by omega)).aligned) (by rw [g10];exact BitVec.add_zero _)
    (paySpan he (i:=idx) (by omega)).wr (x:=(a.words (7*slots a + idx)).toNat) g5 (a.words (7*slots a + idx)).toNat_lt
  have k308 : Held e s308 := fun d hd ne => (r304 _).trans (k304 d hd ne)
  rw [b304] at wr304
  have b308 := wr304
  exact ⟨_,
    _,
    h308,
    p304,
    b308,
    k308,
    (by rw [r304 10, g10]),
    (by rw [r304 11, g11]),
    (by rw [r304 12, g12]),
    (by rw [r304 13, g13])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
