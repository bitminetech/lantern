import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def newLog (e : Env) (_a : Args) : List Event := [
    quiet e 496]


theorem runNew (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 496 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if pick a = 0 then 568 else 500) v t ∧
      Segment e u s v t (newLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s496 := s
  have h496 : Ready e a.preset 496 u s496 := h
  have k496 : Held e s496 := keep
  have b496 : s496.mem = s.mem := rfl
  obtain ⟨u500,s500,h500,p496,m496,r496⟩ := jump496 h496 (pick a = 0) (by rw [g12,show s496.reg 0 = 0 from rfl];exact addrZero (pickLt a))
  have k500 : Held e s500 := fun d hd ne => (r496 _).trans (k496 d hd ne)
  have b500 : s500.mem = s.mem := by rw [m496]
  exact ⟨_,
    _,
    h500,
    p496,
    b500,
    k500,
    (by rw [r496 10, g10]),
    (by rw [r496 12, g12]),
    (by rw [r496 14, g14]),
    (by rw [r496 17, g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
