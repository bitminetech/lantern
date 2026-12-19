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

def beginscanLog (e : Env) (_a : Args) : List Event := [
    quiet e 124,
    quiet e 128]


theorem runBeginScan (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 124 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a 0))
    (g11 : s.reg 11 = addr (atFlag a 0))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators)) :
    ∃ v t, Ready e a.preset 132 v t ∧
      Segment e u s v t (beginscanLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a 0) ∧
      t.reg 11 = addr (atFlag a 0) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (0) ∧
      t.reg 17 = addr (0) := by
  let s124 := s
  have h124 : Ready e a.preset 124 u s124 := h
  have k124 : Held e s124 := keep
  have b124 : s124.mem = s.mem := rfl
  obtain ⟨u128,s128,h128,p124,z124⟩ := writeReg h124 (by decide) (by decide) (addi 16 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode124 a.preset _ h124.board) (lantern_store_size.retireAddi _ _ h124.agree h124.board 16 0 0) rfl 16 (by decide)
    (s124.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
  have x124 : s128.reg 16 = addr (0) := by rw [z124.value,show s124.reg 0 = 0 from rfl];rfl
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : s128.mem = s.mem := by rw [m124]
  obtain ⟨u132,s132,h132,p128,z128⟩ := writeReg h128 (by decide) (by decide) (addi 17 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode128 a.preset _ h128.board) (lantern_store_size.retireAddi _ _ h128.agree h128.board 17 0 0) rfl 17 (by decide)
    (s128.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  have x128 : s132.reg 17 = addr (0) := by rw [z128.value,show s128.reg 0 = 0 from rfl];rfl
  have m128 := z128.mem
  have k132 := k128.put z128 (by unfold Guard;decide)
  have b132 : s132.mem = s.mem := by rw [m128];exact b128
  exact ⟨_,
    _,
    h132,
    (p124.join p128),
    b132,
    k132,
    (by rw [z128.other 10 (by decide), z124.other 10 (by decide), g10]),
    (by rw [z128.other 11 (by decide), z124.other 11 (by decide), g11]),
    (by rw [z128.other 12 (by decide), z124.other 12 (by decide), g12]),
    (by rw [z128.other 13 (by decide), z124.other 13 (by decide), g13]),
    (by rw [z128.other 14 (by decide), z124.other 14 (by decide), g14]),
    (by rw [z128.other 15 (by decide), z124.other 15 (by decide), g15]),
    (by rw [z128.other 16 (by decide), x124]),
    x128⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
