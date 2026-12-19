import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Extra

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def advanceLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    quiet e 72,
    quiet e 76,
    quiet e 80,
    quiet e 84]


theorem runAdvance (_ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.advance idx))
    (_orig : s.mem = m)
    (h : Ready e a.preset 72 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (a.size - idx))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx)) :
    ∃ v t, Ready e a.preset 28 v t ∧
      Segment e u s v t (advanceLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.request) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (a.size-(idx+1)) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a (idx+1)) ∧
      t.reg 16 = addr ((idx+1)) := by
  let s72 := s
  have h72 : Ready e a.preset 72 u s72 := h
  have k72 : Held e s72 := keep
  have b72 : s72.mem = s.mem := rfl
  have hi : idx < a.size := hp
  obtain ⟨u76,s76,h76,p72,z72⟩ := writeReg h72 (by decide) (by decide) (addi 15 15 96)
    (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board) (lantern_store_size.retireAddi _ _ h72.agree h72.board 15 15 96) rfl 15 (by decide)
    (s72.reg 15 + (96 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have x72 : s76.reg 15 = addr (record a idx+96) := by rw [z72.value,g15];exact (plusAddr _ 96 _ rfl)
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = s.mem := by rw [m72]
  obtain ⟨u80,s80,h80,p76,z76⟩ := writeReg h76 (by decide) (by decide) (addi 16 16 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode76 a.preset _ h76.board) (lantern_store_size.retireAddi _ _ h76.agree h76.board 16 16 1) rfl 16 (by decide)
    (s76.reg 16 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have x76 : s80.reg 16 = addr (idx+1) := by rw [z76.value,z72.other 16 (by decide),g16];exact (plusAddr _ 1 _ rfl)
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : s80.mem = s.mem := by rw [m76];exact b76
  obtain ⟨u84,s84,h84,p80,z80⟩ := writeReg h80 (by decide) (by decide) (addi 13 13 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode80 a.preset _ h80.board) (lantern_store_size.retireAddi _ _ h80.agree h80.board 13 13 4095) rfl 13 (by decide)
    (s80.reg 13 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  have x80 : s84.reg 13 = addr (a.size-(idx+1)) := by rw [z80.value,z76.other 13 (by decide),z72.other 13 (by decide),g13];rw [← decLeft hi,BitVec.sub_eq_add_neg];rfl
  have m80 := z80.mem
  have k84 := k80.put z80 (by unfold Guard;decide)
  have b84 : s84.mem = s.mem := by rw [m80];exact b80
  obtain ⟨u88,s88,h88,p84,m84,r84⟩ := jump84 h84
  have k88 : Held e s88 := fun d hd ne => (r84 _).trans (k84 d hd ne)
  have b88 : s88.mem = s.mem := by rw [m84];exact b84
  exact ⟨_,
    _,
    h88,
    (((p72.join p76).join p80).join p84),
    b88,
    k88,
    (by rw [r84 10, z80.other 10 (by decide), z76.other 10 (by decide), z72.other 10 (by decide), g10]),
    (by rw [r84 11, z80.other 11 (by decide), z76.other 11 (by decide), z72.other 11 (by decide), g11]),
    (by rw [r84 12, z80.other 12 (by decide), z76.other 12 (by decide), z72.other 12 (by decide), g12]),
    (by rw [r84 13, x80]),
    (by rw [r84 14, z80.other 14 (by decide), z76.other 14 (by decide), z72.other 14 (by decide), g14]),
    (by rw [r84 15,z80.other 15 (by decide),z76.other 15 (by decide),x72];apply congrArg addr;unfold record;omega),
    (by rw [r84 16, z80.other 16 (by decide), x76])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
