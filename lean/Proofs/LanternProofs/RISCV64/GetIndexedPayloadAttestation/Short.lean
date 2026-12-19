import LanternProofs.PayloadIndexArithmetic
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def shortLog (e : Env) (_a : Args) : List Event := [
    quiet e 236]


theorem runShort (_ha : admitted e m a)
    (h : Ready e a.preset 236 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 240 v t ∧
      Segment e u s v t (shortLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (1) := by
  let s236 := s
  have h236 : Ready e a.preset 236 u s236 := h
  have k236 : Held e s236 := keep
  have b236 : s236.mem = s.mem := rfl
  obtain ⟨u240,s240,h240,p236,z236⟩ := writeReg h236 (by decide) (by decide) (addi 10 0 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode236 a.preset _ h236.board) (lantern_store_size.retireAddi _ _ h236.agree h236.board 10 0 1) rfl 10 (by decide)
    (s236.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  have x236 : s240.reg 10 = addr (1) := by rw [z236.value,show s236.reg 0 = 0 from rfl];rfl
  have m236 := z236.mem
  have k240 := k236.put z236 (by unfold Guard;decide)
  have b240 : s240.mem = s.mem := by rw [m236]
  exact ⟨_,
    _,
    h240,
    p236,
    b240,
    k240,
    x236⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
