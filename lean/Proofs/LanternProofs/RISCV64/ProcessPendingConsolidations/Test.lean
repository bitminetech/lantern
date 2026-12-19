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
def testLog (e : Env) (_a : Args) : List Event := [
    quiet e 48]


theorem runTest (_ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 48 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a)) :
    ∃ v t, Ready e a.mode (if a.count - idx = 0 then 176 else 52) v t ∧
      Segment e u s v t (testLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) := by
  let s48 := s
  have h48 : Ready e a.mode 48 u s48 := h
  have k48 : Held e s48 := keep
  have b48 : s48.mem = s.mem := rfl
  obtain ⟨u52,s52,h52,p48,m48,r48⟩ := jump48 h48 (a.count - idx = 0) (by rw [g12,show s48.reg 0 = 0 from rfl];exact addrZero (remainingLt he idx))
  have k52 : Held e s52 := fun d hd ne => (r48 _).trans (k48 d hd ne)
  have b52 : s52.mem = s.mem := by rw [m48]
  exact ⟨_,
    _,
    h52,
    p48,
    b52,
    k52,
    (by rw [r48 10, g10]),
    (by rw [r48 11, g11]),
    (by rw [r48 12, g12]),
    (by rw [r48 13, g13]),
    (by rw [r48 14, g14]),
    (by rw [r48 28, g28]),
    (by rw [r48 7, g7])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
