import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.RISCV64.ProcessSlashings.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def shortLog (e : Env) (_a : Args) : List Event := [
    quiet e 392]


theorem runShort (_ha : admitted e m a)
    (h : Ready e a.mode 392 u s)
    (keep : Held e s) :
    ∃ v t, Ready e a.mode 396 v t ∧
      Segment e u s v t (shortLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (1) := by
  let s392 := s
  have h392 : Ready e a.mode 392 u s392 := h
  have k392 : Held e s392 := keep
  have b392 : s392.mem = s.mem := rfl
  obtain ⟨u396,s396,h396,p392,z392⟩ := writeReg h392 (by decide) (by decide) (addi 10 0 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode392 a.mode _ h392.board) (lantern_store_size.retireAddi _ _ h392.agree h392.board 10 0 1) rfl 10 (by decide)
    (s392.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h392.pc,h392.sp,rfl,rfl⟩)
  have x392 : s396.reg 10 = addr (1) := by rw [z392.value,show s392.reg 0 = 0 from rfl];rfl
  have m392 := z392.mem
  have k396 := k392.put z392 (by unfold Guard;decide)
  have b396 : s396.mem = s.mem := by rw [m392]
  exact ⟨_,
    _,
    h396,
    p392,
    b396,
    k396,
    x392⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
