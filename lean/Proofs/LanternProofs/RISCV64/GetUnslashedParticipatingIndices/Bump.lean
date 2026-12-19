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

def bumpLog (e : Env) (_a : Args) : List Event := [
    quiet e 188]


theorem runBump (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 188 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (atFlag a idx))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (j)) :
    ∃ v t, Ready e a.preset 192 v t ∧
      Segment e u s v t (bumpLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (atFlag a idx) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (j+1) := by
  let s188 := s
  have h188 : Ready e a.preset 188 u s188 := h
  have k188 : Held e s188 := keep
  have b188 : s188.mem = s.mem := rfl
  obtain ⟨u192,s192,h192,p188,z188⟩ := writeReg h188 (by decide) (by decide) (addi 17 17 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode188 a.preset _ h188.board) (lantern_store_size.retireAddi _ _ h188.agree h188.board 17 17 1) rfl 17 (by decide)
    (s188.reg 17 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h188.pc,h188.sp,rfl,rfl⟩)
  have x188 : s192.reg 17 = addr (j+1) := by rw [z188.value,g17];exact (BitVec.ofNat_add (j) 1).symm
  have m188 := z188.mem
  have k192 := k188.put z188 (by unfold Guard;decide)
  have b192 : s192.mem = s.mem := by rw [m188]
  exact ⟨_,
    _,
    h192,
    p188,
    b192,
    k192,
    (by rw [z188.other 10 (by decide), g10]),
    (by rw [z188.other 11 (by decide), g11]),
    (by rw [z188.other 12 (by decide), g12]),
    (by rw [z188.other 13 (by decide), g13]),
    (by rw [z188.other 14 (by decide), g14]),
    (by rw [z188.other 15 (by decide), g15]),
    (by rw [z188.other 16 (by decide), g16]),
    x188⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
