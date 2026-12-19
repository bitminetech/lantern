import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def testLog (e : Env) (_a : Args) : List Event := [
    quiet e 132]


theorem runTest (_ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 132 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset (if a.validators - idx = 0 then 272 else 136) v t ∧
      Segment e u s v t (testLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) := by
  let s132 := s
  have h132 : Ready e a.preset 132 u s132 := h
  have k132 : Held e s132 := keep
  have b132 : s132.mem = s.mem := rfl
  obtain ⟨u136,s136,h136,p132,m132,r132⟩ := jump132 h132 (a.validators - idx = 0) (by rw [g17,show s132.reg 0 = 0 from rfl];exact addrZero (show a.validators - idx < 2^64 by have := countLt he;omega))
  have k136 : Held e s136 := fun d hd ne => (r132 _).trans (k132 d hd ne)
  have b136 : s136.mem = s.mem := by rw [m132]
  exact ⟨_,
    _,
    h136,
    p132,
    b136,
    k136,
    (by rw [r132 10, g10]),
    (by rw [r132 11, g11]),
    (by rw [r132 12, g12]),
    (by rw [r132 13, g13]),
    (by rw [r132 14, g14]),
    (by rw [r132 15, g15]),
    (by rw [r132 16, g16]),
    (by rw [r132 17, g17])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
