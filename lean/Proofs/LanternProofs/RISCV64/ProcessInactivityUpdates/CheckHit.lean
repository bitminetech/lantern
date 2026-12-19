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
def checkhitLog (e : Env) (_a : Args) : List Event := [
    quiet e 228]


theorem runCheckHit (_ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 228 u s)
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
    ∃ v t, Ready e a.preset (if biasPtr a = 0 then 292 else 232) v t ∧
      Segment e u s v t (checkhitLog e a) ∧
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
  let s228 := s
  have h228 : Ready e a.preset 228 u s228 := h
  have k228 : Held e s228 := keep
  have b228 : s228.mem = s.mem := rfl
  obtain ⟨u232,s232,h232,p228,m228,r228⟩ := jump228 h228 (biasPtr a = 0) (by rw [g11,show s228.reg 0 = 0 from rfl];exact addrZero (ptrLt he))
  have k232 : Held e s232 := fun d hd ne => (r228 _).trans (k228 d hd ne)
  have b232 : s232.mem = s.mem := by rw [m228]
  exact ⟨_,
    _,
    h232,
    p228,
    b232,
    k232,
    (by rw [r228 10, g10]),
    (by rw [r228 11, g11]),
    (by rw [r228 12, g12]),
    (by rw [r228 13, g13]),
    (by rw [r228 14, g14]),
    (by rw [r228 15, g15]),
    (by rw [r228 16, g16]),
    (by rw [r228 17, g17]),
    (by rw [r228 5, g5])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
