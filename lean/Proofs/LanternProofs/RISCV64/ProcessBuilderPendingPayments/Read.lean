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
def readLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 300 false (pay a (7*slots a + idx)) 8]


theorem runRead (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (pay a (7*slots a + idx)) = (a.words (7*slots a + idx)).toNat)
    (_hi : idx < 7*slots a)
    (h : Ready e a.preset 300 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (pay a idx))
    (g11 : s.reg 11 = addr (pay a (7*slots a + idx)))
    (g12 : s.reg 12 = addr (7*slots a - idx))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset 304 v t ∧
      Segment e u s v t (readLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (pay a idx) ∧
      t.reg 11 = addr (pay a (7*slots a + idx)) ∧
      t.reg 12 = addr (7*slots a - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 5 = addr ((a.words (7*slots a + idx)).toNat) := by
  let s300 := s
  have h300 : Ready e a.preset 300 u s300 := h
  have k300 : Held e s300 := keep
  have b300 : s300.mem = s.mem := rfl
  obtain ⟨u304,s304,h304,p300,z300⟩ := load8 h300 (by decide) (by decide)
    5 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode300 a.preset _ h300.board) (pay a (7*slots a + idx)) (paySpan he (i:=(7*slots a + idx)) (by omega)).fit (paySpan he (i:=(7*slots a + idx)) (by omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((paySpan he (i:=(7*slots a + idx)) (by omega)).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x300 : s304.reg 5 = addr ((a.words (7*slots a + idx)).toNat) :=
    z300.value.trans (congrArg addr (show readLE s300.mem (pay a (7*slots a + idx)) 8 = (a.words (7*slots a + idx)).toNat from by rw [b300];exact load))
  have m300 := z300.mem
  have k304 := k300.put z300 (by unfold Guard;decide)
  have b304 : s304.mem = s.mem := by rw [m300]
  exact ⟨_,
    _,
    h304,
    p300,
    b304,
    k304,
    (by rw [z300.other 10 (by decide), g10]),
    (by rw [z300.other 11 (by decide), g11]),
    (by rw [z300.other 12 (by decide), g12]),
    (by rw [z300.other 13 (by decide), g13]),
    x300⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
