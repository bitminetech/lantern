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
def clearLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 308 true (pay a (7*slots a + idx)) 8]


theorem runClear (ha : admitted e m a) (he : Entry m a)
    (_hi : idx < 7*slots a)
    (h : Ready e a.preset 308 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (pay a idx))
    (g11 : s.reg 11 = addr (pay a (7*slots a + idx)))
    (g12 : s.reg 12 = addr (7*slots a - idx))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset 312 v t ∧
      Segment e u s v t (clearLog e a idx) ∧
      Wrote s.mem t.mem (pay a (7*slots a + idx)) 8 (0) ∧
      Held e t ∧
      t.reg 10 = addr (pay a idx) ∧
      t.reg 11 = addr (pay a (7*slots a + idx)) ∧
      t.reg 12 = addr (7*slots a - idx) ∧
      t.reg 13 = addr (a.out) := by
  let s308 := s
  have h308 : Ready e a.preset 308 u s308 := h
  have k308 : Held e s308 := keep
  have b308 : s308.mem = s.mem := rfl
  obtain ⟨u312,s312,h312,p308,r308,wr308⟩ := storeOutput ha h308 (by decide) (by decide)
    0 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode308 a.preset _ h308.board)
    (paySpan he (i:=(7*slots a + idx)) (by omega)).fit ((paySpan he (i:=(7*slots a + idx)) (by omega)).aligned) (by rw [g11];exact BitVec.add_zero _)
    (paySpan he (i:=(7*slots a + idx)) (by omega)).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k312 : Held e s312 := fun d hd ne => (r308 _).trans (k308 d hd ne)
  rw [b308] at wr308
  have b312 := wr308
  exact ⟨_,
    _,
    h312,
    p308,
    b312,
    k312,
    (by rw [r308 10, g10]),
    (by rw [r308 11, g11]),
    (by rw [r308 12, g12]),
    (by rw [r308 13, g13])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
