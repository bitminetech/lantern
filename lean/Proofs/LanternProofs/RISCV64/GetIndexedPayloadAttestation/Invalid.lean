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
def invalidLog (e : Env) (_a : Args) : List Event := [
    quiet e 244]


theorem runInvalid (_ha : admitted e m a)
    (h : Ready e a.preset 244 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 248 v t ∧
      Segment e u s v t (invalidLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (71) := by
  let s244 := s
  have h244 : Ready e a.preset 244 u s244 := h
  have k244 : Held e s244 := keep
  have b244 : s244.mem = s.mem := rfl
  obtain ⟨u248,s248,h248,p244,z244⟩ := writeReg h244 (by decide) (by decide) (addi 10 0 71)
    (by generalize a.preset = pr; cases pr <;> decide) (decode244 a.preset _ h244.board) (lantern_store_size.retireAddi _ _ h244.agree h244.board 10 0 71) rfl 10 (by decide)
    (s244.reg 0 + (71 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h244.pc,h244.sp,rfl,rfl⟩)
  have x244 : s248.reg 10 = addr (71) := by rw [z244.value,show s244.reg 0 = 0 from rfl];rfl
  have m244 := z244.mem
  have k248 := k244.put z244 (by unfold Guard;decide)
  have b248 : s248.mem = s.mem := by rw [m244]
  exact ⟨_,
    _,
    h248,
    p244,
    b248,
    k248,
    x244⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
