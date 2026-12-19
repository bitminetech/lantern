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
def copytestLog (e : Env) (_a : Args) : List Event := [
    quiet e 196]


theorem runCopyTest (_ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 196 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (ticket a j))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode (if a.count - idx = 0 then 232 else 200) v t ∧
      Segment e u s v t (copytestLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (ticket a j) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) := by
  let s196 := s
  have h196 : Ready e a.mode 196 u s196 := h
  have k196 : Held e s196 := keep
  have b196 : s196.mem = s.mem := rfl
  obtain ⟨u200,s200,h200,p196,m196,r196⟩ := jump196 h196 (a.count - idx = 0) (by rw [g12,show s196.reg 0 = 0 from rfl];exact addrZero (remainingLt he idx))
  have k200 : Held e s200 := fun d hd ne => (r196 _).trans (k196 d hd ne)
  have b200 : s200.mem = s.mem := by rw [m196]
  exact ⟨_,
    _,
    h200,
    p196,
    b200,
    k200,
    (by rw [r196 10, g10]),
    (by rw [r196 11, g11]),
    (by rw [r196 12, g12]),
    (by rw [r196 13, g13])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
