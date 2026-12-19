import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def nextLog (e : Env) (_a : Args) : List Event := [
    quiet e 156,
    quiet e 160,
    quiet e 164,
    quiet e 168,
    quiet e 172]


theorem runNext (_ha : admitted e m a)
    (h : Ready e a.preset 156 u s) (orig : Bank m a (5 + idx*6+6) s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (a.first + idx))
    (g12 : s.reg 12 = addr (n+1))
    (g13 : s.reg 13 = addr (dest a idx))
    (g15 : s.reg 15 = addr (2^40)) :
    ∃ v t, Ready e a.preset 104 v t ∧
      Segment e u s v t (nextLog e a) ∧
      Bank m a (5 + idx*6+6) t.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a (idx+1)) ∧
      t.reg 11 = addr (a.first+(idx+1)) ∧
      t.reg 12 = addr (n) ∧
      t.reg 13 = addr (dest a (idx+1)) ∧
      t.reg 15 = addr (2^40) := by
  let s156 := s
  have h156 : Ready e a.preset 156 u s156 := h
  have k156 : Held e s156 := keep
  have b156 : Bank m a (5 + idx*6+6) s156.mem := orig
  obtain ⟨u160,s160,h160,p156,z156⟩ := writeReg h156 (by decide) (by decide) (addi 10 10 40)
    (by generalize a.preset = pr; cases pr <;> decide) (decode156 a.preset _ h156.board) (lantern_store_size.retireAddi _ _ h156.agree h156.board 10 10 40) rfl 10 (by decide)
    (s156.reg 10 + (40 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  have x156 : s160.reg 10 = addr (source a (idx+1)) := by rw [z156.value,g10];exact nextSource a idx
  have m156 := z156.mem
  have k160 := k156.put z156 (by unfold Guard;decide)
  have b160 : Bank m a (5 + idx*6+6) s160.mem := by rw [m156];exact b156
  obtain ⟨u164,s164,h164,p160,z160⟩ := writeReg h160 (by decide) (by decide) (addi 13 13 48)
    (by generalize a.preset = pr; cases pr <;> decide) (decode160 a.preset _ h160.board) (lantern_store_size.retireAddi _ _ h160.agree h160.board 13 13 48) rfl 13 (by decide)
    (s160.reg 13 + (48 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  have x160 : s164.reg 13 = addr (dest a (idx+1)) := by rw [z160.value,z156.other 13 (by decide),g13];exact nextDest a idx
  have m160 := z160.mem
  have k164 := k160.put z160 (by unfold Guard;decide)
  have b164 : Bank m a (5 + idx*6+6) s164.mem := by rw [m160];exact b160
  obtain ⟨u168,s168,h168,p164,z164⟩ := writeReg h164 (by decide) (by decide) (addi 11 11 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode164 a.preset _ h164.board) (lantern_store_size.retireAddi _ _ h164.agree h164.board 11 11 1) rfl 11 (by decide)
    (s164.reg 11 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  have x164 : s168.reg 11 = addr (a.first+(idx+1)) := by rw [z164.value,z160.other 11 (by decide),z156.other 11 (by decide),g11];exact nextNumber a idx
  have m164 := z164.mem
  have k168 := k164.put z164 (by unfold Guard;decide)
  have b168 : Bank m a (5 + idx*6+6) s168.mem := by rw [m164];exact b164
  obtain ⟨u172,s172,h172,p168,z168⟩ := writeReg h168 (by decide) (by decide) (addi 12 12 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode168 a.preset _ h168.board) (lantern_store_size.retireAddi _ _ h168.agree h168.board 12 12 4095) rfl 12 (by decide)
    (s168.reg 12 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have x168 : s172.reg 12 = addr (n) := by rw [z168.value,z164.other 12 (by decide),z160.other 12 (by decide),z156.other 12 (by decide),g12];rw [show addr (n+1) = addr n + addr 1 from BitVec.ofNat_add n 1,BitVec.add_assoc];exact BitVec.add_zero _
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : Bank m a (5 + idx*6+6) s172.mem := by rw [m168];exact b168
  obtain ⟨u176,s176,h176,p172,m172,r172⟩ := jump172 h172
  have k176 : Held e s176 := fun d hd ne => (r172 _).trans (k172 d hd ne)
  have b176 : Bank m a (5 + idx*6+6) s176.mem := by rw [m172];exact b172
  exact ⟨_,
    _,
    h176,
    ((((p156.join p160).join p164).join p168).join p172),
    b176,
    k176,
    (by rw [r172 10, z168.other 10 (by decide), z164.other 10 (by decide), z160.other 10 (by decide), x156]),
    (by rw [r172 11, z168.other 11 (by decide), x164]),
    (by rw [r172 12, x168]),
    (by rw [r172 13, z168.other 13 (by decide), z164.other 13 (by decide), x160]),
    (by rw [r172 15, z168.other 15 (by decide), z164.other 15 (by decide), z160.other 15 (by decide), z156.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
