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
def countLog (e : Env) (a : Args) : List Event := [
    rwEvent e 280 true (header a+8) 8]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e a.preset 280 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (pay a (7*slots a)))
    (g16 : s.reg 16 = addr (finalCount a))
    (g28 : s.reg 28 = addr (header a)) :
    ∃ v t, Ready e a.preset 284 v t ∧
      Segment e u s v t (countLog e a) ∧
      Wrote s.mem t.mem (header a+8) 8 (finalCount a) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (pay a (7*slots a)) := by
  let s280 := s
  have h280 : Ready e a.preset 280 u s280 := h
  have k280 : Held e s280 := keep
  have b280 : s280.mem = s.mem := rfl
  obtain ⟨u284,s284,h284,p280,r280,wr280⟩ := storeOutput ha h280 (by decide) (by decide)
    16 28 8 (by generalize a.preset = pr; cases pr <;> decide) (decode280 a.preset _ h280.board)
    (countSpan he).fit ((countSpan he).aligned) (by rw [g28];apply plusAddr (y:=8);omega)
    (countSpan he).wr (x:=finalCount a) g16 (finalLt he en)
  have k284 : Held e s284 := fun d hd ne => (r280 _).trans (k280 d hd ne)
  rw [b280] at wr280
  have b284 := wr280
  exact ⟨_,
    _,
    h284,
    p280,
    b284,
    k284,
    (by rw [r280 10, g10]),
    (by rw [r280 13, g13]),
    (by rw [r280 11, g11])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
