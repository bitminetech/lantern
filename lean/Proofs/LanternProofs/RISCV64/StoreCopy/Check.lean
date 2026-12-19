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
def checkLog (e : Env) (_a : Args) : List Event := [
    quiet e 364]


theorem runCheck (_ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e a.preset 364 u s)
    (keep : Held e s)
    (g15 : s.reg 15 = addr (a.validators-a.count))
    (g17 : s.reg 17 = addr (cell a a.count)) :
    ∃ v t, Ready e a.preset (if a.count = a.validators then 400 else 368) v t ∧
      Segment e u s v t (checkLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 15 = addr (a.validators-a.count) ∧
      t.reg 17 = addr (cell a a.count) := by
  let s364 := s
  have h364 : Ready e a.preset 364 u s364 := h
  have k364 : Held e s364 := keep
  have b364 : s364.mem = s.mem := rfl
  obtain ⟨u368,s368,h368,p364,m364,r364⟩ := jump364 h364 (a.count = a.validators) (by rw [g15,show s364.reg 0 = 0 from rfl];exact more he en)
  have k368 : Held e s368 := fun d hd ne => (r364 _).trans (k364 d hd ne)
  have b368 : s368.mem = s.mem := by rw [m364]
  exact ⟨_,
    _,
    h368,
    p364,
    b368,
    k368,
    (by rw [r364 15, g15]),
    (by rw [r364 17, g17])⟩

end Lantern.Proofs.RISCV64.StoreCopy
