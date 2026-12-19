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
def capacityLog (e : Env) (_a : Args) : List Event := [
    quiet e 60,
    quiet e 64,
    quiet e 68]


theorem runCapacity (_ha : admitted e m a) (he : Entry m a)
    (fits : offsetOf a ≤ a.capacity)
    (h : Ready e a.preset 60 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g12 : s.reg 12 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (offsetOf a))
    (g5 : s.reg 5 = addr (nodeStride a.preset))
    (g13 : s.reg 13 = addr (a.capacity)) :
    ∃ v t, Ready e a.preset (if slots a < a.validators then 408 else 72) v t ∧
      Segment e u s v t (capacityLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.store) ∧
      t.reg 12 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (offsetOf a) ∧
      t.reg 5 = addr (nodeStride a.preset) := by
  let s60 := s
  have h60 : Ready e a.preset 60 u s60 := h
  have k60 : Held e s60 := keep
  have b60 : s60.mem = s.mem := rfl
  obtain ⟨u64,s64,h64,p60,z60⟩ := writeReg h60 (by decide) (by decide) (alu 13 13 16 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode60 a.preset _ h60.board) (lantern_validator_room.retireGpr h60.agree h60.board 4 _ 13 _ (exec_RTYPE _ s60 (h60.agree.regs.next _) 16 13 13 .SUB)) rfl 13 (by decide)
    (s60.reg 13 - s60.reg 16) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have x60 : s64.reg 13 = addr (a.capacity-offsetOf a) := by rw [z60.value,g13,g16,addrDiff fits]
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : s64.mem = s.mem := by rw [m60]
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by decide) (by decide) (shift 13 13 5 .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode64 a.preset _ h64.board) (lantern_store_size.retireSrl _ _ h64.agree h64.board 13 13 5) rfl 13 (by decide)
    (s64.reg 13 >>> (5 : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have x64 : s68.reg 13 = addr (slots a) := by rw [z64.value,x60];exact Eq.trans (show _ = addr (a.capacity-offsetOf a) >>> (5:Nat) by generalize a.preset = pr;cases pr <;> rfl) (slotShift he)
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : s68.mem = s.mem := by rw [m64];exact b64
  obtain ⟨u72,s72,h72,p68,m68,r68⟩ := jump68 h68 (slots a < a.validators) (by rw [x64,z64.other 15 (by decide),z60.other 15 (by decide),g15,addrVal (by have := bounds he;unfold slots;omega : slots a < 2^64),addrVal (by have := bounds he;omega : a.validators < 2^64)])
  have k72 : Held e s72 := fun d hd ne => (r68 _).trans (k68 d hd ne)
  have b72 : s72.mem = s.mem := by rw [m68];exact b68
  exact ⟨_,
    _,
    h72,
    ((p60.join p64).join p68),
    b72,
    k72,
    (by rw [r68 10, z64.other 10 (by decide), z60.other 10 (by decide), g10]),
    (by rw [r68 12, z64.other 12 (by decide), z60.other 12 (by decide), g12]),
    (by rw [r68 15, z64.other 15 (by decide), z60.other 15 (by decide), g15]),
    (by rw [r68 16, z64.other 16 (by decide), z60.other 16 (by decide), g16]),
    (by rw [r68 5, z64.other 5 (by decide), z60.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.StoreCopy
