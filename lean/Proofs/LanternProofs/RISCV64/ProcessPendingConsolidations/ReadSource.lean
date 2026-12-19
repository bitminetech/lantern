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
def readsourceLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 200 false (ticket a idx) 8]


theorem runReadSource (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (ticket a idx) = src a idx)
    (hi : idx < a.count)
    (h : Ready e a.mode 200 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (ticket a j))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode 204 v t ∧
      Segment e u s v t (readsourceLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (ticket a j) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 5 = addr (src a idx) := by
  let s200 := s
  have h200 : Ready e a.mode 200 u s200 := h
  have k200 : Held e s200 := keep
  have b200 : s200.mem = s.mem := rfl
  obtain ⟨u204,s204,h204,p200,z200⟩ := load8 h200 (by decide) (by decide)
    5 (by decide) 11 0 (by generalize a.mode = pr; cases pr <;> decide) (decode200 a.mode _ h200.board) (ticket a idx) (ticketSpan he hi (off:=0) (by decide)).fit (ticketSpan he hi (off:=0) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((ticketSpan he hi (off:=0) (by decide)).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x200 : s204.reg 5 = addr (src a idx) :=
    z200.value.trans (congrArg addr (show readLE s200.mem (ticket a idx) 8 = src a idx from by rw [b200];exact load))
  have m200 := z200.mem
  have k204 := k200.put z200 (by unfold Guard;decide)
  have b204 : s204.mem = s.mem := by rw [m200]
  exact ⟨_,
    _,
    h204,
    p200,
    b204,
    k204,
    (by rw [z200.other 10 (by decide), g10]),
    (by rw [z200.other 11 (by decide), g11]),
    (by rw [z200.other 12 (by decide), g12]),
    (by rw [z200.other 13 (by decide), g13]),
    x200⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
