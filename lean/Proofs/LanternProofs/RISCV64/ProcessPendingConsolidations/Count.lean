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
def countLog (e : Env) (a : Args) : List Event := [
    rwEvent e 184 true (queueField a+8) 8]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 184 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a)) :
    ∃ v t, Ready e a.mode 188 v t ∧
      Segment e u s v t (countLog e a) ∧
      Wrote s.mem t.mem (queueField a+8) 8 (a.count - idx) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) := by
  let s184 := s
  have h184 : Ready e a.mode 184 u s184 := h
  have k184 : Held e s184 := keep
  have b184 : s184.mem = s.mem := rfl
  obtain ⟨u188,s188,h188,p184,r184,wr184⟩ := storeOutput ha h184 (by decide) (by decide)
    12 28 8 (by generalize a.mode = pr; cases pr <;> decide) (decode184 a.mode _ h184.board)
    (countSpan he).fit ((countSpan he).aligned) (by rw [g28];exact (BitVec.ofNat_add (queueField a) 8).symm)
    (countSpan he).wr (x:=a.count - idx) g12 (remainingLt he _)
  have k188 : Held e s188 := fun d hd ne => (r184 _).trans (k184 d hd ne)
  rw [b184] at wr184
  have b188 := wr184
  exact ⟨_,
    _,
    h188,
    p184,
    b188,
    k188,
    (by rw [r184 10, g10]),
    (by rw [r184 11, g11]),
    (by rw [r184 12, g12]),
    (by rw [r184 13, g13]),
    (by rw [r184 14, g14]),
    (by rw [r184 28, g28]),
    (by rw [r184 7, g7])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
