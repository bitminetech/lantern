import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.RISCV64.AddValidatorToRegistry.Octet

noncomputable section
namespace Lantern.Proofs.RISCV64.AddValidatorToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry hiding shift
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Profile}

open Lantern.Reference.ForkDataRoot (Wrote)

def pathSmallLog (e : Env) (_a : Args) : List Event := [
    quiet e 416]

theorem runSmall (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e (profile a) 416 u s)
    (keep : Held e s)
    (orig : s.mem = m) :
    ∃ v t, Ready e (profile a) 420 v t ∧
      Segment e u s v t (pathSmallLog e a) ∧
      Held e t ∧
      t.mem = m ∧
      t.reg 10 = addr (1) := by
  let s0 := s
  have h0 : Ready e (profile a) 416 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = m := orig
  obtain ⟨u1,s1,h1,p0,z0⟩ := writeReg h0 (by decide) (by decide) (addi 10 0 1)
    (by generalize profile a = pr;cases pr <;> decide) (decode416 (profile a) _ h0.board) (lantern_validator_room.retireAddi _ _ h0.agree h0.board 10 0 1) rfl 10 (by decide)
    (s0.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s1.reg 10 = addr (1) := by rw [z0.value,show s0.reg 0 = 0 by rfl];rfl
  have m0 := z0.mem
  have k1 := k0.put z0 (by unfold Guard;decide)
  have b1 : s1.mem = m := by rw [m0];exact b0
  exact ⟨_,
    _,
    h1,
    p0,
    k1,
    b1,
    by rw [x0]⟩

end Lantern.Proofs.RISCV64.AddValidatorToRegistry
