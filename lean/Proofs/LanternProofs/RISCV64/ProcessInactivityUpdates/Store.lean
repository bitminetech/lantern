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
def storeLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 248 true (dest a idx) 8]


theorem runStore (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators)
    (small : updated a idx < 2^64)
    (h : Ready e a.preset 248 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx))
    (g5 : s.reg 5 = addr (updated a idx)) :
    ∃ v t, Ready e a.preset 252 v t ∧
      Segment e u s v t (storeLog e a idx) ∧
      Wrote s.mem t.mem (dest a idx) 8 (updated a idx) ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) := by
  let s248 := s
  have h248 : Ready e a.preset 248 u s248 := h
  have k248 : Held e s248 := keep
  have b248 : s248.mem = s.mem := rfl
  obtain ⟨u252,s252,h252,p248,r248,wr248⟩ := storeOutput ha h248 (by decide) (by decide)
    5 16 0 (by generalize a.preset = pr; cases pr <;> decide) (decode248 a.preset _ h248.board)
    (destSpan he hi).fit ((destSpan he hi).aligned) (by rw [g16];exact BitVec.add_zero _)
    (destSpan he hi).wr (x:=updated a idx) g5 small
  have k252 : Held e s252 := fun d hd ne => (r248 _).trans (k248 d hd ne)
  rw [b248] at wr248
  have b252 := wr248
  exact ⟨_,
    _,
    h252,
    p248,
    b252,
    k252,
    (by rw [r248 10, g10]),
    (by rw [r248 11, g11]),
    (by rw [r248 12, g12]),
    (by rw [r248 13, g13]),
    (by rw [r248 14, g14]),
    (by rw [r248 15, g15]),
    (by rw [r248 16, g16]),
    (by rw [r248 17, g17])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
