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

def nextLog (e : Env) (_a : Args) : List Event := [
    quiet e 192,
    quiet e 196,
    quiet e 200,
    quiet e 204]


theorem runNext (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 192 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (atFlag a idx))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (j)) :
    ∃ v t, Ready e a.preset 132 v t ∧
      Segment e u s v t (nextLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a (idx+1)) ∧
      t.reg 11 = addr (atFlag a (idx+1)) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (idx+1) ∧
      t.reg 17 = addr (j) := by
  let s192 := s
  have h192 : Ready e a.preset 192 u s192 := h
  have k192 : Held e s192 := keep
  have b192 : s192.mem = s.mem := rfl
  obtain ⟨u196,s196,h196,p192,z192⟩ := writeReg h192 (by decide) (by decide) (addi 10 10 128)
    (by generalize a.preset = pr; cases pr <;> decide) (decode192 a.preset _ h192.board) (lantern_store_size.retireAddi _ _ h192.agree h192.board 10 10 128) rfl 10 (by decide)
    (s192.reg 10 + (128 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  have x192 : s196.reg 10 = addr (source a (idx+1)) := by rw [z192.value,g10];exact sourceNext a idx
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : s196.mem = s.mem := by rw [m192]
  obtain ⟨u200,s200,h200,p196,z196⟩ := writeReg h196 (by decide) (by decide) (addi 11 11 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode196 a.preset _ h196.board) (lantern_store_size.retireAddi _ _ h196.agree h196.board 11 11 1) rfl 11 (by decide)
    (s196.reg 11 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h196.pc,h196.sp,rfl,rfl⟩)
  have x196 : s200.reg 11 = addr (atFlag a (idx+1)) := by rw [z196.value,z192.other 11 (by decide),g11];exact flagNext a idx
  have m196 := z196.mem
  have k200 := k196.put z196 (by unfold Guard;decide)
  have b200 : s200.mem = s.mem := by rw [m196];exact b196
  obtain ⟨u204,s204,h204,p200,z200⟩ := writeReg h200 (by decide) (by decide) (addi 16 16 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode200 a.preset _ h200.board) (lantern_store_size.retireAddi _ _ h200.agree h200.board 16 16 1) rfl 16 (by decide)
    (s200.reg 16 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  have x200 : s204.reg 16 = addr (idx+1) := by rw [z200.value,z196.other 16 (by decide),z192.other 16 (by decide),g16];exact (BitVec.ofNat_add (idx) 1).symm
  have m200 := z200.mem
  have k204 := k200.put z200 (by unfold Guard;decide)
  have b204 : s204.mem = s.mem := by rw [m200];exact b200
  obtain ⟨u208,s208,h208,p204,m204,r204⟩ := jump204 h204
  have k208 : Held e s208 := fun d hd ne => (r204 _).trans (k204 d hd ne)
  have b208 : s208.mem = s.mem := by rw [m204];exact b204
  exact ⟨_,
    _,
    h208,
    (((p192.join p196).join p200).join p204),
    b208,
    k208,
    (by rw [r204 10, z200.other 10 (by decide), z196.other 10 (by decide), x192]),
    (by rw [r204 11, z200.other 11 (by decide), x196]),
    (by rw [r204 12, z200.other 12 (by decide), z196.other 12 (by decide), z192.other 12 (by decide), g12]),
    (by rw [r204 13, z200.other 13 (by decide), z196.other 13 (by decide), z192.other 13 (by decide), g13]),
    (by rw [r204 14, z200.other 14 (by decide), z196.other 14 (by decide), z192.other 14 (by decide), g14]),
    (by rw [r204 15, z200.other 15 (by decide), z196.other 15 (by decide), z192.other 15 (by decide), g15]),
    (by rw [r204 16, x200]),
    (by rw [r204 17, z200.other 17 (by decide), z196.other 17 (by decide), z192.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
