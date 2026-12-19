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
def debitLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 160 true (cell a (src a idx)) 8]


theorem runDebit (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e a.mode 160 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (cell a (src a idx)))
    (_g15 : s.reg 15 = addr (cell a (dst a idx)))
    (_g5 : s.reg 5 = addr (moved a idx xs))
    (g16 : s.reg 16 = addr (debit a idx xs)) :
    ∃ v t, Ready e a.mode 164 v t ∧
      Segment e u s v t (debitLog e a idx) ∧
      Wrote s.mem t.mem (cell a (src a idx)) 8 (debit a idx xs) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) := by
  let s160 := s
  have h160 : Ready e a.mode 160 u s160 := h
  have k160 : Held e s160 := keep
  have b160 : s160.mem = s.mem := rfl
  obtain ⟨u164,s164,h164,p160,r160,wr160⟩ := storeOutput ha h160 (by decide) (by decide)
    16 17 0 (by generalize a.mode = pr; cases pr <;> decide) (decode160 a.mode _ h160.board)
    (cellSpan he (he.indices idx hi).1).fit ((cellSpan he (he.indices idx hi).1).aligned) (by rw [g17];exact BitVec.add_zero _)
    (cellSpan he (he.indices idx hi).1).wr (x:=debit a idx xs) g16 (debitLt ..)
  have k164 : Held e s164 := fun d hd ne => (r160 _).trans (k160 d hd ne)
  rw [b160] at wr160
  have b164 := wr160
  exact ⟨_,
    _,
    h164,
    p160,
    b164,
    k164,
    (by rw [r160 10, g10]),
    (by rw [r160 11, g11]),
    (by rw [r160 12, g12]),
    (by rw [r160 13, g13]),
    (by rw [r160 14, g14]),
    (by rw [r160 28, g28]),
    (by rw [r160 7, g7])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
