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
def puttargetLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 212 true (ticket a j+8) 8]


theorem runPutTarget (ha : admitted e m a) (he : Entry m a)
    (hj : j < a.count)
    (h : Ready e a.mode 212 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (ticket a j))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g5 : s.reg 5 = addr (dst a idx)) :
    ∃ v t, Ready e a.mode 216 v t ∧
      Segment e u s v t (puttargetLog e a j) ∧
      Wrote s.mem t.mem (ticket a j+8) 8 (dst a idx) ∧
      Held e t ∧
      t.reg 10 = addr (ticket a j) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) := by
  let s212 := s
  have h212 : Ready e a.mode 212 u s212 := h
  have k212 : Held e s212 := keep
  have b212 : s212.mem = s.mem := rfl
  obtain ⟨u216,s216,h216,p212,r212,wr212⟩ := storeOutput ha h212 (by decide) (by decide)
    5 10 8 (by generalize a.mode = pr; cases pr <;> decide) (decode212 a.mode _ h212.board)
    (copySpan he hj (off:=8) (by decide)).fit ((copySpan he hj (off:=8) (by decide)).aligned) (by rw [g10];exact (BitVec.ofNat_add (ticket a j) 8).symm)
    (copySpan he hj (off:=8) (by decide)).wr (x:=dst a idx) g5 (dstLt ..)
  have k216 : Held e s216 := fun d hd ne => (r212 _).trans (k212 d hd ne)
  rw [b212] at wr212
  have b216 := wr212
  exact ⟨_,
    _,
    h216,
    p212,
    b216,
    k216,
    (by rw [r212 10, g10]),
    (by rw [r212 11, g11]),
    (by rw [r212 12, g12]),
    (by rw [r212 13, g13])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
