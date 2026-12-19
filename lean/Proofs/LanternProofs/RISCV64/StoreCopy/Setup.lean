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
def setupLog (e : Env) (_a : Args) : List Event := [
    quiet e 72,
    quiet e 76,
    quiet e 80,
    quiet e 84,
    quiet e 88]


theorem runSetup (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 72 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g12 : s.reg 12 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (offsetOf a))
    (g5 : s.reg 5 = addr (nodeStride a.preset)) :
    ∃ v t, Ready e a.preset 92 v t ∧
      Segment e u s v t (setupLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.store) ∧
      t.reg 12 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (offsetOf a) ∧
      t.reg 5 = addr (nodeStride a.preset) ∧
      t.reg 30 = addr (32) ∧
      t.reg 17 = addr (a.out+8) ∧
      t.reg 11 = addr (a.store+8) ∧
      t.reg 13 = addr (2216) := by
  let s72 := s
  have h72 : Ready e a.preset 72 u s72 := h
  have k72 : Held e s72 := keep
  have b72 : s72.mem = s.mem := rfl
  obtain ⟨u76,s76,h76,p72,z72⟩ := writeReg h72 (by decide) (by decide) (addi 11 10 8)
    (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board) (lantern_store_size.retireAddi _ _ h72.agree h72.board 11 10 8) rfl 11 (by decide)
    (s72.reg 10 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have x72 : s76.reg 11 = addr (a.store+8) := by rw [z72.value,g10];exact plusAddr _ 8 _ rfl
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = s.mem := by rw [m72]
  obtain ⟨u80,s80,h80,p76,z76⟩ := writeReg h76 (by decide) (by decide) (addi 17 12 8)
    (by generalize a.preset = pr; cases pr <;> decide) (decode76 a.preset _ h76.board) (lantern_store_size.retireAddi _ _ h76.agree h76.board 17 12 8) rfl 17 (by decide)
    (s76.reg 12 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have x76 : s80.reg 17 = addr (a.out+8) := by rw [z76.value,z72.other 12 (by decide),g12];exact plusAddr _ 8 _ rfl
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : s80.mem = s.mem := by rw [m76];exact b76
  obtain ⟨u84,s84,h84,p80,z80⟩ := writeReg h80 (by decide) (by decide) (addi 13 0 1112)
    (by generalize a.preset = pr; cases pr <;> decide) (decode80 a.preset _ h80.board) (lantern_store_size.retireAddi _ _ h80.agree h80.board 13 0 1112) rfl 13 (by decide)
    (s80.reg 0 + (1112 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  have x80 : s84.reg 13 = addr (1112) := by rw [z80.value,show s80.reg 0 = 0 from rfl];rfl
  have m80 := z80.mem
  have k84 := k80.put z80 (by unfold Guard;decide)
  have b84 : s84.mem = s.mem := by rw [m80];exact b80
  obtain ⟨u88,s88,h88,p84,z84⟩ := writeReg h84 (by decide) (by decide) (addi 13 13 1104)
    (by generalize a.preset = pr; cases pr <;> decide) (decode84 a.preset _ h84.board) (lantern_store_size.retireAddi _ _ h84.agree h84.board 13 13 1104) rfl 13 (by decide)
    (s84.reg 13 + (1104 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have x84 : s88.reg 13 = addr (2216) := by rw [z84.value,x80];exact plusAddr _ 1104 _ rfl
  have m84 := z84.mem
  have k88 := k84.put z84 (by unfold Guard;decide)
  have b88 : s88.mem = s.mem := by rw [m84];exact b84
  obtain ⟨u92,s92,h92,p88,z88⟩ := writeReg h88 (by decide) (by decide) (addi 30 0 32)
    (by generalize a.preset = pr; cases pr <;> decide) (decode88 a.preset _ h88.board) (lantern_store_size.retireAddi _ _ h88.agree h88.board 30 0 32) rfl 30 (by decide)
    (s88.reg 0 + (32 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have x88 : s92.reg 30 = addr (32) := by rw [z88.value,show s88.reg 0 = 0 from rfl];rfl
  have m88 := z88.mem
  have k92 := k88.put z88 (by unfold Guard;decide)
  have b92 : s92.mem = s.mem := by rw [m88];exact b88
  exact ⟨_,
    _,
    h92,
    ((((p72.join p76).join p80).join p84).join p88),
    b92,
    k92,
    (by rw [z88.other 10 (by decide), z84.other 10 (by decide), z80.other 10 (by decide), z76.other 10 (by decide), z72.other 10 (by decide), g10]),
    (by rw [z88.other 12 (by decide), z84.other 12 (by decide), z80.other 12 (by decide), z76.other 12 (by decide), z72.other 12 (by decide), g12]),
    (by rw [z88.other 15 (by decide), z84.other 15 (by decide), z80.other 15 (by decide), z76.other 15 (by decide), z72.other 15 (by decide), g15]),
    (by rw [z88.other 16 (by decide), z84.other 16 (by decide), z80.other 16 (by decide), z76.other 16 (by decide), z72.other 16 (by decide), g16]),
    (by rw [z88.other 5 (by decide), z84.other 5 (by decide), z80.other 5 (by decide), z76.other 5 (by decide), z72.other 5 (by decide), g5]),
    x88,
    (by rw [z88.other 17 (by decide), z84.other 17 (by decide), z80.other 17 (by decide), x76]),
    (by rw [z88.other 11 (by decide), z84.other 11 (by decide), z80.other 11 (by decide), z76.other 11 (by decide), x72]),
    (by rw [z88.other 13 (by decide), x84])⟩

end Lantern.Proofs.RISCV64.StoreCopy
