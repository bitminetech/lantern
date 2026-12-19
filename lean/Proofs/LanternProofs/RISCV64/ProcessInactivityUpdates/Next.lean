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
def nextLog (e : Env) (_a : Args) : List Event := [
    quiet e 252,
    quiet e 256,
    quiet e 260,
    quiet e 264,
    quiet e 268]


theorem runNext (_ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e a.preset 252 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset 132 v t ∧
      Segment e u s v t (nextLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a (idx+1)) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a (idx+1)) ∧
      t.reg 16 = addr (dest a (idx+1)) ∧
      t.reg 17 = addr (a.validators-(idx+1)) := by
  let s252 := s
  have h252 : Ready e a.preset 252 u s252 := h
  have k252 : Held e s252 := keep
  have b252 : s252.mem = s.mem := rfl
  obtain ⟨u256,s256,h256,p252,z252⟩ := writeReg h252 (by decide) (by decide) (addi 10 10 128)
    (by generalize a.preset = pr; cases pr <;> decide) (decode252 a.preset _ h252.board) (lantern_store_size.retireAddi _ _ h252.agree h252.board 10 10 128) rfl 10 (by decide)
    (s252.reg 10 + (128 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h252.pc,h252.sp,rfl,rfl⟩)
  have x252 : s256.reg 10 = addr (source a (idx+1)) := by rw [z252.value,g10];exact sourceNext a idx
  have m252 := z252.mem
  have k256 := k252.put z252 (by unfold Guard;decide)
  have b256 : s256.mem = s.mem := by rw [m252]
  obtain ⟨u260,s260,h260,p256,z256⟩ := writeReg h256 (by decide) (by decide) (addi 15 15 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode256 a.preset _ h256.board) (lantern_store_size.retireAddi _ _ h256.agree h256.board 15 15 1) rfl 15 (by decide)
    (s256.reg 15 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h256.pc,h256.sp,rfl,rfl⟩)
  have x256 : s260.reg 15 = addr (atFlag a (idx+1)) := by rw [z256.value,z252.other 15 (by decide),g15];exact flagNext a idx
  have m256 := z256.mem
  have k260 := k256.put z256 (by unfold Guard;decide)
  have b260 : s260.mem = s.mem := by rw [m256];exact b256
  obtain ⟨u264,s264,h264,p260,z260⟩ := writeReg h260 (by decide) (by decide) (addi 16 16 8)
    (by generalize a.preset = pr; cases pr <;> decide) (decode260 a.preset _ h260.board) (lantern_store_size.retireAddi _ _ h260.agree h260.board 16 16 8) rfl 16 (by decide)
    (s260.reg 16 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
  have x260 : s264.reg 16 = addr (dest a (idx+1)) := by rw [z260.value,z256.other 16 (by decide),z252.other 16 (by decide),g16];exact destNext a idx
  have m260 := z260.mem
  have k264 := k260.put z260 (by unfold Guard;decide)
  have b264 : s264.mem = s.mem := by rw [m260];exact b260
  obtain ⟨u268,s268,h268,p264,z264⟩ := writeReg h264 (by decide) (by decide) (addi 17 17 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode264 a.preset _ h264.board) (lantern_store_size.retireAddi _ _ h264.agree h264.board 17 17 4095) rfl 17 (by decide)
    (s264.reg 17 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)
  have x264 : s268.reg 17 = addr (a.validators-(idx+1)) := by rw [z264.value,z260.other 17 (by decide),z256.other 17 (by decide),z252.other 17 (by decide),g17];rw [← decLeft hi,BitVec.sub_eq_add_neg];rfl
  have m264 := z264.mem
  have k268 := k264.put z264 (by unfold Guard;decide)
  have b268 : s268.mem = s.mem := by rw [m264];exact b264
  obtain ⟨u272,s272,h272,p268,m268,r268⟩ := jump268 h268
  have k272 : Held e s272 := fun d hd ne => (r268 _).trans (k268 d hd ne)
  have b272 : s272.mem = s.mem := by rw [m268];exact b268
  exact ⟨_,
    _,
    h272,
    ((((p252.join p256).join p260).join p264).join p268),
    b272,
    k272,
    (by rw [r268 10, z264.other 10 (by decide), z260.other 10 (by decide), z256.other 10 (by decide), x252]),
    (by rw [r268 11, z264.other 11 (by decide), z260.other 11 (by decide), z256.other 11 (by decide), z252.other 11 (by decide), g11]),
    (by rw [r268 12, z264.other 12 (by decide), z260.other 12 (by decide), z256.other 12 (by decide), z252.other 12 (by decide), g12]),
    (by rw [r268 13, z264.other 13 (by decide), z260.other 13 (by decide), z256.other 13 (by decide), z252.other 13 (by decide), g13]),
    (by rw [r268 14, z264.other 14 (by decide), z260.other 14 (by decide), z256.other 14 (by decide), z252.other 14 (by decide), g14]),
    (by rw [r268 15, z264.other 15 (by decide), z260.other 15 (by decide), x256]),
    (by rw [r268 16, z264.other 16 (by decide), x260]),
    (by rw [r268 17, x264])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
