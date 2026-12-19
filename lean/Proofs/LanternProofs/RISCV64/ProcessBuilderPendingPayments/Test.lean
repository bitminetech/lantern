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
def testLog (e : Env) (_a : Args) : List Event := [
    quiet e 108]


theorem runTest (_ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 108 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (entryAt a a.count))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g11 : s.reg 11 = addr (record a idx))
    (g12 : s.reg 12 = addr (current a))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset (if a.validators - idx = 0 then 156 else 112) v t ∧
      Segment e u s v t (testLog e a) ∧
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
      t.reg 17 = addr (acc) := by
  let s108 := s
  have h108 : Ready e a.preset 108 u s108 := h
  have k108 : Held e s108 := keep
  have b108 : s108.mem = s.mem := rfl
  obtain ⟨u112,s112,h112,p108,m108,r108⟩ := jump108 h108 (a.validators - idx = 0) (by rw [g14,show s108.reg 0 = 0 from rfl];exact addrZero (leftLt he idx))
  have k112 : Held e s112 := fun d hd ne => (r108 _).trans (k108 d hd ne)
  have b112 : s112.mem = s.mem := by rw [m108]
  exact ⟨_,
    _,
    h112,
    p108,
    b112,
    k112,
    (by rw [r108 10, g10]),
    (by rw [r108 13, g13]),
    (by rw [r108 15, g15]),
    (by rw [r108 16, g16]),
    (by rw [r108 28, g28]),
    (by rw [r108 14, g14]),
    (by rw [r108 11, g11]),
    (by rw [r108 12, g12]),
    (by rw [r108 17, g17])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
