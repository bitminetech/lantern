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

def previouslimitLog (e : Env) (_a : Args) : List Event := [
    quiet e 116,
    quiet e 120,
    quiet e 124,
    quiet e 128,
    quiet e 132]


theorem runPreviousLimit (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 116 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (previous a))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (shifted a))
    (g17 : s.reg 17 = addr (header a))
    (g5 : s.reg 5 = addr (firstSlot a (previous a))) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ firstSlot a (previous a)+history a then 600 else 136) v t ∧
      Segment e u s v t (previouslimitLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr ((a.total.toNat+a.total.toNat)) ∧
      t.reg 12 = addr (previous a) ∧
      t.reg 13 = addr (a.currPtr) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (shifted a) ∧
      t.reg 17 = addr (header a) := by
  let s116 := s
  have h116 : Ready e a.preset 116 u s116 := h
  have k116 : Held e s116 := keep
  have b116 : s116.mem = s.mem := rfl
  obtain ⟨u120,s120,h120,p116,z116⟩ := writeReg h116 (by decide) (by decide) (addi 28 0 (if a.preset = .mainnet then 512 else 4))
    (by generalize a.preset = pr; cases pr <;> decide) (decode116 a.preset _ h116.board) (lantern_store_size.retireAddi _ _ h116.agree h116.board 28 0 (if a.preset = .mainnet then 512 else 4)) rfl 28 (by decide)
    (s116.reg 0 + ((if a.preset = .mainnet then 512 else 4) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  have x116 : s120.reg 28 = addr (history a / 16) := by rw [z116.value,show s116.reg 0 = 0 from rfl];unfold history;generalize a.preset = pr;cases pr <;> rfl
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : s120.mem = s.mem := by rw [m116]
  obtain ⟨u124,s124,h124,p120,z120⟩ := writeReg h120 (by decide) (by decide) (shift 28 28 4 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode120 a.preset _ h120.board) (lantern_store_size.retireSll _ _ h120.agree h120.board 28 28 4) rfl 28 (by decide)
    (s120.reg 28 <<< (4:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  have x120 : s124.reg 28 = addr (history a) := by rw [z120.value,x116];unfold history;generalize a.preset = pr;cases pr <;> rfl
  have m120 := z120.mem
  have k124 := k120.put z120 (by unfold Guard;decide)
  have b124 : s124.mem = s.mem := by rw [m120];exact b120
  obtain ⟨u128,s128,h128,p124,z124⟩ := writeReg h124 (by decide) (by decide) (addi 7 5 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode124 a.preset _ h124.board) (lantern_store_size.retireAddi _ _ h124.agree h124.board 7 5 0) rfl 7 (by decide)
    (s124.reg 5 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
  have x124 : s128.reg 7 = addr (firstSlot a (previous a)) := by rw [z124.value,z120.other 5 (by decide),z116.other 5 (by decide),g5];exact BitVec.add_zero _
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : s128.mem = s.mem := by rw [m124];exact b124
  obtain ⟨u132,s132,h132,p128,z128⟩ := writeReg h128 (by decide) (by decide) (alu 5 5 28 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode128 a.preset _ h128.board) (lantern_store_size.retireAdd _ _ h128.agree h128.board 5 5 28) rfl 5 (by decide)
    (s128.reg 5 + s128.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  have x128 : s132.reg 5 = addr (firstSlot a (previous a)+history a) := by rw [z128.value,z124.other 5 (by decide),z120.other 5 (by decide),z116.other 5 (by decide),g5,z124.other 28 (by decide),x120];exact plusAddr (firstSlot a (previous a)) (history a) (firstSlot a (previous a)+history a) (by rfl)
  have m128 := z128.mem
  have k132 := k128.put z128 (by unfold Guard;decide)
  have b132 : s132.mem = s.mem := by rw [m128];exact b128
  obtain ⟨u136,s136,h136,p132,m132,r132⟩ := jump132 h132 (2^64 ≤ firstSlot a (previous a)+history a) (by rw [x128,z128.other 7 (by decide),x124];exact carry _ _ (firstLt (a:=a) (Nat.le_refl _) (Nat.sub_le _ 1)) (show history a < 2^64 by have := params a;omega))
  have k136 : Held e s136 := fun d hd ne => (r132 _).trans (k132 d hd ne)
  have b136 : s136.mem = s.mem := by rw [m132];exact b132
  exact ⟨_,
    _,
    h136,
    ((((p116.join p120).join p124).join p128).join p132),
    b136,
    k136,
    (by rw [r132 10, z128.other 10 (by decide), z124.other 10 (by decide), z120.other 10 (by decide), z116.other 10 (by decide), g10]),
    (by rw [r132 11, z128.other 11 (by decide), z124.other 11 (by decide), z120.other 11 (by decide), z116.other 11 (by decide), g11]),
    (by rw [r132 12, z128.other 12 (by decide), z124.other 12 (by decide), z120.other 12 (by decide), z116.other 12 (by decide), g12]),
    (by rw [r132 13, z128.other 13 (by decide), z124.other 13 (by decide), z120.other 13 (by decide), z116.other 13 (by decide), g13]),
    (by rw [r132 14, z128.other 14 (by decide), z124.other 14 (by decide), z120.other 14 (by decide), z116.other 14 (by decide), g14]),
    (by rw [r132 15, z128.other 15 (by decide), z124.other 15 (by decide), z120.other 15 (by decide), z116.other 15 (by decide), g15]),
    (by rw [r132 16, z128.other 16 (by decide), z124.other 16 (by decide), z120.other 16 (by decide), z116.other 16 (by decide), g16]),
    (by rw [r132 17, z128.other 17 (by decide), z124.other 17 (by decide), z120.other 17 (by decide), z116.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
