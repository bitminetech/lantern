import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def floorLog (e : Env) (_a : Args) : List Event := [
    quiet e 156,
    quiet e 160,
    quiet e 164]


theorem runFloor (_ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e a.preset 156 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (entryAt a a.count))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset (if 1000000000 ≤ acc then 172 else 168) v t ∧
      Segment e u s v t (floorLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (entryAt a a.count) ∧
      t.reg 16 = addr (a.count) ∧
      t.reg 28 = addr (header a) ∧
      t.reg 17 = addr (acc) ∧
      t.reg 5 = addr (1000000000) := by
  let s156 := s
  have h156 : Ready e a.preset 156 u s156 := h
  have k156 : Held e s156 := keep
  have b156 : s156.mem = s.mem := rfl
  obtain ⟨u160,s160,h160,p156,z156⟩ := writeReg h156 (by decide) (by decide) (high 5 244141)
    (by generalize a.preset = pr; cases pr <;> decide) (decode156 a.preset _ h156.board) (lantern_validator_room.retireGpr h156.agree h156.board 4 _ 5 _ (run_UTYPE_LUI _ 244141 5)) rfl 5 (by decide)
    (((244141 : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  have x156 : s160.reg 5 = addr (((244141 : BitVec 20).toNat * 4096)) := by rw [z156.value];generalize a.preset = pr;cases pr <;> rfl
  have m156 := z156.mem
  have k160 := k156.put z156 (by unfold Guard;decide)
  have b160 : s160.mem = s.mem := by rw [m156]
  obtain ⟨u164,s164,h164,p160,z160⟩ := writeReg h160 (by decide) (by decide) (addi 5 5 2560)
    (by generalize a.preset = pr; cases pr <;> decide) (decode160 a.preset _ h160.board) (lantern_store_size.retireAddi _ _ h160.agree h160.board 5 5 2560) rfl 5 (by decide)
    (s160.reg 5 + (2560 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  have x160 : s164.reg 5 = addr (1000000000) := by rw [z160.value,x156];generalize a.preset = pr;cases pr <;> rfl
  have m160 := z160.mem
  have k164 := k160.put z160 (by unfold Guard;decide)
  have b164 : s164.mem = s.mem := by rw [m160];exact b160
  obtain ⟨u168,s168,h168,p164,m164,r164⟩ := jump164 h164 (1000000000 ≤ acc) (by rw [z160.other 17 (by decide),z156.other 17 (by decide),g17,x160,addrVal small,addrVal (show 1000000000 < 2^64 by decide)])
  have k168 : Held e s168 := fun d hd ne => (r164 _).trans (k164 d hd ne)
  have b168 : s168.mem = s.mem := by rw [m164];exact b164
  exact ⟨_,
    _,
    h168,
    ((p156.join p160).join p164),
    b168,
    k168,
    (by rw [r164 10, z160.other 10 (by decide), z156.other 10 (by decide), g10]),
    (by rw [r164 13, z160.other 13 (by decide), z156.other 13 (by decide), g13]),
    (by rw [r164 15, z160.other 15 (by decide), z156.other 15 (by decide), g15]),
    (by rw [r164 16, z160.other 16 (by decide), z156.other 16 (by decide), g16]),
    (by rw [r164 28, z160.other 28 (by decide), z156.other 28 (by decide), g28]),
    (by rw [r164 17, z160.other 17 (by decide), z156.other 17 (by decide), g17]),
    (by rw [r164 5, x160])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
