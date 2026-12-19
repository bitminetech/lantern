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

def emitLog (e : Env) (a : Args) (j : Nat) : List Event := [
    quiet e 176,
    quiet e 180,
    rwEvent e 184 true (dest a j+24) 8]


theorem runEmit (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators)
    (room : extent a ≤ a.room)
    (hj : j < a.validators)
    (h : Ready e a.preset 176 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (atFlag a idx))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (j)) :
    ∃ v t, Ready e a.preset 188 v t ∧
      Segment e u s v t (emitLog e a j) ∧
      Wrote s.mem t.mem (dest a j+24) 8 (idx) ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (atFlag a idx) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (j) := by
  let s176 := s
  have h176 : Ready e a.preset 176 u s176 := h
  have k176 : Held e s176 := keep
  have b176 : s176.mem = s.mem := rfl
  obtain ⟨u180,s180,h180,p176,z176⟩ := writeReg h176 (by decide) (by decide) (shift 5 17 3 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode176 a.preset _ h176.board) (lantern_store_size.retireSll _ _ h176.agree h176.board 5 17 3) rfl 5 (by decide)
    (s176.reg 17 <<< (3:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  have x176 : s180.reg 5 = addr (j*8) := by rw [z176.value,g17,leftShift]
  have m176 := z176.mem
  have k180 := k176.put z176 (by unfold Guard;decide)
  have b180 : s180.mem = s.mem := by rw [m176]
  obtain ⟨u184,s184,h184,p180,z180⟩ := writeReg h180 (by decide) (by decide) (alu 5 14 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode180 a.preset _ h180.board) (lantern_store_size.retireAdd _ _ h180.agree h180.board 5 14 5) rfl 5 (by decide)
    (s180.reg 14 + s180.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  have x180 : s184.reg 5 = addr (dest a j) := by rw [z180.value,z176.other 14 (by decide),g14,x176];exact (BitVec.ofNat_add (a.out) (j*8)).symm
  have m180 := z180.mem
  have k184 := k180.put z180 (by unfold Guard;decide)
  have b184 : s184.mem = s.mem := by rw [m180];exact b180
  obtain ⟨u188,s188,h188,p184,r184,wr184⟩ := storeOutput ha h184 (by decide) (by decide)
    16 5 24 (by generalize a.preset = pr; cases pr <;> decide) (decode184 a.preset _ h184.board)
    (destSpan he room hj).fit ((destSpan he room hj).aligned rfl) (by rw [x180];exact (BitVec.ofNat_add (dest a j) 24).symm)
    (destSpan he room hj).wr (x:=idx) (by rw [z180.other 16 (by decide), z176.other 16 (by decide), g16]) (Nat.lt_trans hi he.validatorsLt)
  have k188 : Held e s188 := fun d hd ne => (r184 _).trans (k184 d hd ne)
  rw [b184] at wr184
  have b188 := wr184
  exact ⟨_,
    _,
    h188,
    ((p176.join p180).join p184),
    b188,
    k188,
    (by rw [r184 10, z180.other 10 (by decide), z176.other 10 (by decide), g10]),
    (by rw [r184 11, z180.other 11 (by decide), z176.other 11 (by decide), g11]),
    (by rw [r184 12, z180.other 12 (by decide), z176.other 12 (by decide), g12]),
    (by rw [r184 13, z180.other 13 (by decide), z176.other 13 (by decide), g13]),
    (by rw [r184 14, z180.other 14 (by decide), z176.other 14 (by decide), g14]),
    (by rw [r184 15, z180.other 15 (by decide), z176.other 15 (by decide), g15]),
    (by rw [r184 16, z180.other 16 (by decide), z176.other 16 (by decide), g16]),
    (by rw [r184 17, z180.other 17 (by decide), z176.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
