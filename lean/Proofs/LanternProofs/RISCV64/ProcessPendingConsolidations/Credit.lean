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
def creditLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 148 true (cell a (dst a idx)) 8]


theorem runCredit (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (small : credit a idx xs < 2^64)
    (h : Ready e a.mode 148 u s)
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
    (g5 : s.reg 5 = addr (moved a idx xs))
    (g16 : s.reg 16 = addr (credit a idx xs)) :
    ∃ v t, Ready e a.mode 152 v t ∧
      Segment e u s v t (creditLog e a idx) ∧
      Wrote s.mem t.mem (cell a (dst a idx)) 8 (credit a idx xs) ∧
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
      t.reg 5 = addr (moved a idx xs) := by
  let s148 := s
  have h148 : Ready e a.mode 148 u s148 := h
  have k148 : Held e s148 := keep
  have b148 : s148.mem = s.mem := rfl
  obtain ⟨u152,s152,h152,p148,r148,wr148⟩ := storeOutput ha h148 (by decide) (by decide)
    16 15 0 (by generalize a.mode = pr; cases pr <;> decide) (decode148 a.mode _ h148.board)
    (cellSpan he (he.indices idx hi).2).fit ((cellSpan he (he.indices idx hi).2).aligned) (by rw [g15];exact BitVec.add_zero _)
    (cellSpan he (he.indices idx hi).2).wr (x:=credit a idx xs) g16 small
  have k152 : Held e s152 := fun d hd ne => (r148 _).trans (k148 d hd ne)
  rw [b148] at wr148
  have b152 := wr148
  exact ⟨_,
    _,
    h152,
    p148,
    b152,
    k152,
    (by rw [r148 10, g10]),
    (by rw [r148 11, g11]),
    (by rw [r148 12, g12]),
    (by rw [r148 13, g13]),
    (by rw [r148 14, g14]),
    (by rw [r148 28, g28]),
    (by rw [r148 7, g7]),
    (by rw [r148 17, g17]),
    (by rw [r148 15, g15]),
    (by rw [r148 5, g5])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
