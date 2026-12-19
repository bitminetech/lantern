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
def multiplyLog (e : Env) (_a : Args) : List Event := [
    quiet e 24,
    quiet e 28,
    quiet e 32]


theorem runMultiply (_ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 24 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g12 : s.reg 12 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g14 : s.reg 14 = addr (a.nodes)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ allocated a then 408 else 36) v t ∧
      Segment e u s v t (multiplyLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.store) ∧
      t.reg 12 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 14 = addr (a.nodes) ∧
      t.reg 5 = addr (nodeStride a.preset) := by
  let s24 := s
  have h24 : Ready e a.preset 24 u s24 := h
  have k24 : Held e s24 := keep
  have b24 : s24.mem = s.mem := rfl
  obtain ⟨u28,s28,h28,p24,z24⟩ := writeReg h24 (by decide) (by decide) (addi 5 0 (if a.preset = .mainnet then 576 else 328))
    (by generalize a.preset = pr; cases pr <;> decide) (decode24 a.preset _ h24.board) (lantern_store_size.retireAddi _ _ h24.agree h24.board 5 0 (if a.preset = .mainnet then 576 else 328)) rfl 5 (by decide)
    (s24.reg 0 + ((if a.preset = .mainnet then 576 else 328) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have x24 : s28.reg 5 = addr (nodeStride a.preset) := by rw [z24.value,show s24.reg 0 = 0 from rfl];generalize a.preset = pr;cases pr <;> rfl
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : s28.mem = s.mem := by rw [m24]
  obtain ⟨u32,s32,h32,p28,z28⟩ := writeReg h28 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 5,.Regidx 14,.Regidx 17,lantern_store_size.mulhuOp)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode28 a.preset _ h28.board) (lantern_validator_room.retireGpr h28.agree h28.board 4 _ 17 _ (exec_MUL _ _ (h28.agree.regs.next _) 5 14 17 lantern_store_size.mulhuOp)) rfl 17 (by decide)
    (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s28.reg 14) (s28.reg 5) .High) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have x28 : s32.reg 17 = addr (allocated a / 2^64) := by rw [z28.value,mult_unsigned_high,z24.other 14 (by decide),g14,x24,addrVal (by have := bounds he;omega : a.nodes < 2^64),addrVal (strideLt a)];rfl
  have m28 := z28.mem
  have k32 := k28.put z28 (by unfold Guard;decide)
  have b32 : s32.mem = s.mem := by rw [m28];exact b28
  obtain ⟨u36,s36,h36,p32,m32,r32⟩ := jump32 h32 (2^64 ≤ allocated a) (by rw [x28,show s32.reg 0 = 0 from rfl];exact highZero he)
  have k36 : Held e s36 := fun d hd ne => (r32 _).trans (k32 d hd ne)
  have b36 : s36.mem = s.mem := by rw [m32];exact b32
  exact ⟨_,
    _,
    h36,
    ((p24.join p28).join p32),
    b36,
    k36,
    (by rw [r32 10, z28.other 10 (by decide), z24.other 10 (by decide), g10]),
    (by rw [r32 12, z28.other 12 (by decide), z24.other 12 (by decide), g12]),
    (by rw [r32 15, z28.other 15 (by decide), z24.other 15 (by decide), g15]),
    (by rw [r32 14, z28.other 14 (by decide), z24.other 14 (by decide), g14]),
    (by rw [r32 5, z28.other 5 (by decide), x24])⟩

end Lantern.Proofs.RISCV64.StoreCopy
