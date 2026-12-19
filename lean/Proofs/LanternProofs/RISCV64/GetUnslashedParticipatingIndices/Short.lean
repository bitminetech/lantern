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

def shortLog (e : Env) (_a : Args) : List Event := [
    quiet e 220]


theorem runShort (_ha : admitted e m a)
    (h : Ready e a.preset 220 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 224 v t ∧
      Segment e u s v t (shortLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (1) := by
  let s220 := s
  have h220 : Ready e a.preset 220 u s220 := h
  have k220 : Held e s220 := keep
  have b220 : s220.mem = s.mem := rfl
  obtain ⟨u224,s224,h224,p220,z220⟩ := writeReg h220 (by decide) (by decide) (addi 10 0 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode220 a.preset _ h220.board) (lantern_store_size.retireAddi _ _ h220.agree h220.board 10 0 1) rfl 10 (by decide)
    (s220.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
  have x220 : s224.reg 10 = addr (1) := by rw [z220.value,show s220.reg 0 = 0 from rfl];rfl
  have m220 := z220.mem
  have k224 := k220.put z220 (by unfold Guard;decide)
  have b224 : s224.mem = s.mem := by rw [m220]
  exact ⟨_,
    _,
    h224,
    p220,
    b224,
    k224,
    x220⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
