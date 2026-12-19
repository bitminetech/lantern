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
def offsetLog (e : Env) (_a : Args) : List Event := [
    quiet e 36,
    quiet e 40,
    quiet e 44,
    quiet e 48]


theorem runOffset (_ha : admitted e m a) (he : Entry m a)
    (small : allocated a < 2^64)
    (h : Ready e a.preset 36 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g12 : s.reg 12 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g14 : s.reg 14 = addr (a.nodes))
    (g5 : s.reg 5 = addr (nodeStride a.preset)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ offsetOf a then 408 else 52) v t ∧
      Segment e u s v t (offsetLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.store) ∧
      t.reg 12 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (offsetOf a) ∧
      t.reg 5 = addr (nodeStride a.preset) := by
  let s36 := s
  have h36 : Ready e a.preset 36 u s36 := h
  have k36 : Held e s36 := keep
  have b36 : s36.mem = s.mem := rfl
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 5,.Regidx 14,.Regidx 14,lantern_store_size.mulOp)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode36 a.preset _ h36.board) (lantern_validator_room.retireGpr h36.agree h36.board 4 _ 14 _ (exec_MUL _ _ (h36.agree.regs.next _) 5 14 14 lantern_store_size.mulOp)) rfl 14 (by decide)
    (mult_to_bits_half (l := 64) .Signed .Signed (s36.reg 14) (s36.reg 5) .Low) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have x36 : s40.reg 14 = addr (allocated a) := by rw [z36.value,mult_signed_low,g14,g5,addrVal (by have := bounds he;omega : a.nodes < 2^64),addrVal (strideLt a)];apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat];rfl
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : s40.mem = s.mem := by rw [m36]
  obtain ⟨u44,s44,h44,p40,z40⟩ := writeReg h40 (by decide) (by decide) (addi 16 14 1112)
    (by generalize a.preset = pr; cases pr <;> decide) (decode40 a.preset _ h40.board) (lantern_store_size.retireAddi _ _ h40.agree h40.board 16 14 1112) rfl 16 (by decide)
    (s40.reg 14 + (1112 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have x40 : s44.reg 16 = addr (allocated a+1112) := by rw [z40.value,x36];exact plusAddr _ 1112 _ rfl
  have m40 := z40.mem
  have k44 := k40.put z40 (by unfold Guard;decide)
  have b44 : s44.mem = s.mem := by rw [m40];exact b40
  obtain ⟨u48,s48,h48,p44,z44⟩ := writeReg h44 (by decide) (by decide) (addi 16 16 1112)
    (by generalize a.preset = pr; cases pr <;> decide) (decode44 a.preset _ h44.board) (lantern_store_size.retireAddi _ _ h44.agree h44.board 16 16 1112) rfl 16 (by decide)
    (s44.reg 16 + (1112 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have x44 : s48.reg 16 = addr (offsetOf a) := by rw [z44.value,x40];exact plusAddr _ 1112 _ (by unfold offsetOf Lantern.Reference.StoreCopy.start StoreSize.fixedBytes;omega)
  have m44 := z44.mem
  have k48 := k44.put z44 (by unfold Guard;decide)
  have b48 : s48.mem = s.mem := by rw [m44];exact b44
  obtain ⟨u52,s52,h52,p48,m48,r48⟩ := jump48 h48 (2^64 ≤ offsetOf a) (by rw [x44,z44.other 14 (by decide),z40.other 14 (by decide),x36];exact carry _ 2224 small (by decide))
  have k52 : Held e s52 := fun d hd ne => (r48 _).trans (k48 d hd ne)
  have b52 : s52.mem = s.mem := by rw [m48];exact b48
  exact ⟨_,
    _,
    h52,
    (((p36.join p40).join p44).join p48),
    b52,
    k52,
    (by rw [r48 10, z44.other 10 (by decide), z40.other 10 (by decide), z36.other 10 (by decide), g10]),
    (by rw [r48 12, z44.other 12 (by decide), z40.other 12 (by decide), z36.other 12 (by decide), g12]),
    (by rw [r48 15, z44.other 15 (by decide), z40.other 15 (by decide), z36.other 15 (by decide), g15]),
    (by rw [r48 16, x44]),
    (by rw [r48 5, z44.other 5 (by decide), z40.other 5 (by decide), z36.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.StoreCopy
