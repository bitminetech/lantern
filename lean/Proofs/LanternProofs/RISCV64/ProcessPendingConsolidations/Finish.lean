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
def finishLog (e : Env) (a : Args) : List Event := [
    rwEvent e 176 false (queueField a+8) 8,
    quiet e 180]


theorem runFinish (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs)
    (h : Ready e a.mode 176 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a)) :
    ∃ v t, Ready e a.mode (if a.count - idx = a.count then 232 else 184) v t ∧
      Segment e u s v t (finishLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) := by
  let s176 := s
  have h176 : Ready e a.mode 176 u s176 := h
  have k176 : Held e s176 := keep
  have b176 : s176.mem = s.mem := rfl
  obtain ⟨u180,s180,h180,p176,z176⟩ := load8 h176 (by decide) (by decide)
    5 (by decide) 28 8 (by generalize a.mode = pr; cases pr <;> decide) (decode176 a.mode _ h176.board) (queueField a+8) (queueSpan he (off:=8) (by decide)).fit (queueSpan he (off:=8) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((queueSpan he (off:=8) (by decide)).rd q hq))
    (by rw [g28];exact (BitVec.ofNat_add (queueField a) 8).symm)
  have x176 : s180.reg 5 = addr (a.count) :=
    z176.value.trans (congrArg addr (show readLE s176.mem (queueField a+8) 8 = a.count from by rw [b176];exact (read.read (queueSpan he (off:=8) (by decide)).toInput).trans he.pendingCount))
  have m176 := z176.mem
  have k180 := k176.put z176 (by unfold Guard;decide)
  have b180 : s180.mem = s.mem := by rw [m176]
  obtain ⟨u184,s184,h184,p180,m180,r180⟩ := jump180 h180 (a.count - idx = a.count) (by rw [z176.other 12 (by decide),g12,x176];exact (sameAddr (remainingLt he idx) (countLt he)))
  have k184 : Held e s184 := fun d hd ne => (r180 _).trans (k180 d hd ne)
  have b184 : s184.mem = s.mem := by rw [m180];exact b180
  exact ⟨_,
    _,
    h184,
    (p176.join p180),
    b184,
    k184,
    (by rw [r180 10, z176.other 10 (by decide), g10]),
    (by rw [r180 11, z176.other 11 (by decide), g11]),
    (by rw [r180 12, z176.other 12 (by decide), g12]),
    (by rw [r180 13, z176.other 13 (by decide), g13]),
    (by rw [r180 14, z176.other 14 (by decide), g14]),
    (by rw [r180 28, z176.other 28 (by decide), g28]),
    (by rw [r180 7, z176.other 7 (by decide), g7])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
