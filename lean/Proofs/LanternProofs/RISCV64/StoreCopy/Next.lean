import LanternProofs.StoreResizeArithmetic
import LanternProofs.RISCV64.StoreCopy.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def nextLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    quiet e 388,
    quiet e 392,
    quiet e 396]


theorem runNext (_ha : admitted e m a) (he : Entry m a)
    (_en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e a.preset 388 u s)
    (keep : Held e s)
    (g15 : s.reg 15 = addr (a.validators - idx))
    (g17 : s.reg 17 = addr (cell a idx))
    (g14 : s.reg 14 = addr (2^64-1)) :
    ∃ v t, Ready e a.preset (if idx+1 < a.validators then 372 else 400) v t ∧
      Segment e u s v t (nextLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 15 = addr (a.validators-(idx+1)) ∧
      t.reg 17 = addr (cell a (idx+1)) ∧
      t.reg 14 = addr (2^64-1) := by
  let s388 := s
  have h388 : Ready e a.preset 388 u s388 := h
  have k388 : Held e s388 := keep
  have b388 : s388.mem = s.mem := rfl
  obtain ⟨u392,s392,h392,p388,z388⟩ := writeReg h388 (by decide) (by decide) (addi 17 17 32)
    (by generalize a.preset = pr; cases pr <;> decide) (decode388 a.preset _ h388.board) (lantern_store_size.retireAddi _ _ h388.agree h388.board 17 17 32) rfl 17 (by decide)
    (s388.reg 17 + (32 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h388.pc,h388.sp,rfl,rfl⟩)
  have x388 : s392.reg 17 = addr (cell a (idx+1)) := by rw [z388.value,g17];exact plusAddr _ 32 _ (by unfold cell StoreSize.validatorStride;omega)
  have m388 := z388.mem
  have k392 := k388.put z388 (by unfold Guard;decide)
  have b392 : s392.mem = s.mem := by rw [m388]
  obtain ⟨u396,s396,h396,p392,z392⟩ := writeReg h392 (by decide) (by decide) (addi 15 15 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode392 a.preset _ h392.board) (lantern_store_size.retireAddi _ _ h392.agree h392.board 15 15 4095) rfl 15 (by decide)
    (s392.reg 15 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h392.pc,h392.sp,rfl,rfl⟩)
  have x392 : s396.reg 15 = addr (a.validators-(idx+1)) := by rw [z392.value,z388.other 15 (by decide),g15];rw [← decLeft hi,BitVec.sub_eq_add_neg];rfl
  have m392 := z392.mem
  have k396 := k392.put z392 (by unfold Guard;decide)
  have b396 : s396.mem = s.mem := by rw [m392];exact b392
  obtain ⟨u400,s400,h400,p396,m396,r396⟩ := jump396 h396 (idx+1 < a.validators) (by rw [x392,show s396.reg 0 = 0 from rfl];exact nonzero hi (by have := bounds he;omega))
  have k400 : Held e s400 := fun d hd ne => (r396 _).trans (k396 d hd ne)
  have b400 : s400.mem = s.mem := by rw [m396];exact b396
  exact ⟨_,
    _,
    h400,
    ((p388.join p392).join p396),
    b400,
    k400,
    (by rw [r396 15, x392]),
    (by rw [r396 17, z392.other 17 (by decide), x388]),
    (by rw [r396 14, z392.other 14 (by decide), z388.other 14 (by decide), g14])⟩

end Lantern.Proofs.RISCV64.StoreCopy
