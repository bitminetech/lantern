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
def recoverLog (e : Env) (_a : Args) : List Event := [
    quiet e 232]


theorem runRecover (_ha : admitted e m a) (_he : Entry m a)
    (small : n < 2^64)
    (h : Ready e a.preset 232 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx))
    (g5 : s.reg 5 = addr (n)) :
    ∃ v t, Ready e a.preset (if recovery a ≤ n then 244 else 236) v t ∧
      Segment e u s v t (recoverLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) ∧
      t.reg 5 = addr (n) := by
  let s232 := s
  have h232 : Ready e a.preset 232 u s232 := h
  have k232 : Held e s232 := keep
  have b232 : s232.mem = s.mem := rfl
  obtain ⟨u236,s236,h236,p232,m232,r232⟩ := jump232 h232 (recovery a ≤ n) (by rw [g5,g12,addrVal small,addrVal (recoveryLt a)])
  have k236 : Held e s236 := fun d hd ne => (r232 _).trans (k232 d hd ne)
  have b236 : s236.mem = s.mem := by rw [m232]
  exact ⟨_,
    _,
    h236,
    p232,
    b236,
    k236,
    (by rw [r232 10, g10]),
    (by rw [r232 11, g11]),
    (by rw [r232 12, g12]),
    (by rw [r232 13, g13]),
    (by rw [r232 14, g14]),
    (by rw [r232 15, g15]),
    (by rw [r232 16, g16]),
    (by rw [r232 17, g17]),
    (by rw [r232 5, g5])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
