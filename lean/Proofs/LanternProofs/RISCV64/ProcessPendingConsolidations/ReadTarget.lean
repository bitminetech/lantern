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
def readtargetLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 208 false (ticket a idx+8) 8]


theorem runReadTarget (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (ticket a idx+8) = dst a idx)
    (hi : idx < a.count)
    (h : Ready e a.mode 208 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (ticket a j))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode 212 v t ∧
      Segment e u s v t (readtargetLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (ticket a j) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 5 = addr (dst a idx) := by
  let s208 := s
  have h208 : Ready e a.mode 208 u s208 := h
  have k208 : Held e s208 := keep
  have b208 : s208.mem = s.mem := rfl
  obtain ⟨u212,s212,h212,p208,z208⟩ := load8 h208 (by decide) (by decide)
    5 (by decide) 11 8 (by generalize a.mode = pr; cases pr <;> decide) (decode208 a.mode _ h208.board) (ticket a idx+8) (ticketSpan he hi (off:=8) (by decide)).fit (ticketSpan he hi (off:=8) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((ticketSpan he hi (off:=8) (by decide)).rd q hq))
    (by rw [g11];exact (BitVec.ofNat_add (ticket a idx) 8).symm)
  have x208 : s212.reg 5 = addr (dst a idx) :=
    z208.value.trans (congrArg addr (show readLE s208.mem (ticket a idx+8) 8 = dst a idx from by rw [b208];exact load))
  have m208 := z208.mem
  have k212 := k208.put z208 (by unfold Guard;decide)
  have b212 : s212.mem = s.mem := by rw [m208]
  exact ⟨_,
    _,
    h212,
    p208,
    b212,
    k212,
    (by rw [z208.other 10 (by decide), g10]),
    (by rw [z208.other 11 (by decide), g11]),
    (by rw [z208.other 12 (by decide), g12]),
    (by rw [z208.other 13 (by decide), g13]),
    x208⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
