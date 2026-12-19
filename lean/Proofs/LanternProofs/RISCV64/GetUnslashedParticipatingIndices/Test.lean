import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)

def testLog (e : Env) (_a : Args) : List Event := [
    quiet e 132]


theorem runTest (_ha : admitted e m a) (he : Entry m a)
    (hi : idx < 2^64)
    (h : Ready e a.preset 132 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (atFlag a idx))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (j)) :
    ∃ v t, Ready e a.preset (if a.validators ≤ idx then 208 else 136) v t ∧
      Segment e u s v t (testLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (atFlag a idx) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (j) := by
  let s132 := s
  have h132 : Ready e a.preset 132 u s132 := h
  have k132 : Held e s132 := keep
  have b132 : s132.mem = s.mem := rfl
  obtain ⟨u136,s136,h136,p132,m132,r132⟩ := jump132 h132 (a.validators ≤ idx) (by rw [g16,g15,addrVal hi,addrVal he.validatorsLt])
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

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
