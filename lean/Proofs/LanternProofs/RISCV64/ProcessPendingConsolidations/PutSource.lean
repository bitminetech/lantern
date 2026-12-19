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
def putsourceLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 204 true (ticket a j) 8]


theorem runPutSource (ha : admitted e m a) (he : Entry m a)
    (hj : j < a.count)
    (h : Ready e a.mode 204 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (ticket a j))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g5 : s.reg 5 = addr (src a idx)) :
    ∃ v t, Ready e a.mode 208 v t ∧
      Segment e u s v t (putsourceLog e a j) ∧
      Wrote s.mem t.mem (ticket a j) 8 (src a idx) ∧
      Held e t ∧
      t.reg 10 = addr (ticket a j) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) := by
  let s204 := s
  have h204 : Ready e a.mode 204 u s204 := h
  have k204 : Held e s204 := keep
  have b204 : s204.mem = s.mem := rfl
  obtain ⟨u208,s208,h208,p204,r204,wr204⟩ := storeOutput ha h204 (by decide) (by decide)
    5 10 0 (by generalize a.mode = pr; cases pr <;> decide) (decode204 a.mode _ h204.board)
    (copySpan he hj (off:=0) (by decide)).fit ((copySpan he hj (off:=0) (by decide)).aligned) (by rw [g10];exact BitVec.add_zero _)
    (copySpan he hj (off:=0) (by decide)).wr (x:=src a idx) g5 (srcLt ..)
  have k208 : Held e s208 := fun d hd ne => (r204 _).trans (k204 d hd ne)
  rw [b204] at wr204
  have b208 := wr204
  exact ⟨_,
    _,
    h208,
    p204,
    b208,
    k208,
    (by rw [r204 10, g10]),
    (by rw [r204 11, g11]),
    (by rw [r204 12, g12]),
    (by rw [r204 13, g13])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
