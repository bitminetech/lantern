import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def tripleleftLog (e : Env) (_a : Args) : List Event := [
    quiet e 20,
    quiet e 24,
    quiet e 28]


theorem runTripleLeft (_ha : admitted e m a) (_he : Entry m a)
    (ok : (a.left.toNat+a.left.toNat) < 2^64)
    (h : Ready e a.preset 20 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.totalPtr))
    (g12 : s.reg 12 = addr (a.left.toNat))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g5 : s.reg 5 = addr ((a.left.toNat+a.left.toNat))) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ (a.left.toNat+a.left.toNat)+a.left.toNat then 600 else 32) v t ∧
      Segment e u s v t (tripleleftLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.totalPtr) ∧
      t.reg 13 = addr (a.currPtr) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 5 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat) := by
  let s20 := s
  have h20 : Ready e a.preset 20 u s20 := h
  have k20 : Held e s20 := keep
  have b20 : s20.mem = s.mem := rfl
  obtain ⟨u24,s24,h24,p20,z20⟩ := writeReg h20 (by decide) (by decide) (addi 7 5 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode20 a.preset _ h20.board) (lantern_store_size.retireAddi _ _ h20.agree h20.board 7 5 0) rfl 7 (by decide)
    (s20.reg 5 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have x20 : s24.reg 7 = addr ((a.left.toNat+a.left.toNat)) := by rw [z20.value,g5];exact BitVec.add_zero _
  have m20 := z20.mem
  have k24 := k20.put z20 (by unfold Guard;decide)
  have b24 : s24.mem = s.mem := by rw [m20]
  obtain ⟨u28,s28,h28,p24,z24⟩ := writeReg h24 (by decide) (by decide) (alu 5 5 12 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode24 a.preset _ h24.board) (lantern_store_size.retireAdd _ _ h24.agree h24.board 5 5 12) rfl 5 (by decide)
    (s24.reg 5 + s24.reg 12) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have x24 : s28.reg 5 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat) := by rw [z24.value,z20.other 5 (by decide),g5,z20.other 12 (by decide),g12];exact plusAddr ((a.left.toNat+a.left.toNat)) (a.left.toNat) ((a.left.toNat+a.left.toNat)+a.left.toNat) (by rfl)
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : s28.mem = s.mem := by rw [m24];exact b24
  obtain ⟨u32,s32,h32,p28,m28,r28⟩ := jump28 h28 (2^64 ≤ (a.left.toNat+a.left.toNat)+a.left.toNat) (by rw [x24,z24.other 7 (by decide),x20];exact carry _ _ ok a.left.toNat_lt)
  have k32 : Held e s32 := fun d hd ne => (r28 _).trans (k28 d hd ne)
  have b32 : s32.mem = s.mem := by rw [m28];exact b28
  exact ⟨_,
    _,
    h32,
    ((p20.join p24).join p28),
    b32,
    k32,
    (by rw [r28 10, z24.other 10 (by decide), z20.other 10 (by decide), g10]),
    (by rw [r28 11, z24.other 11 (by decide), z20.other 11 (by decide), g11]),
    (by rw [r28 13, z24.other 13 (by decide), z20.other 13 (by decide), g13]),
    (by rw [r28 14, z24.other 14 (by decide), z20.other 14 (by decide), g14]),
    (by rw [r28 5, x24])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
