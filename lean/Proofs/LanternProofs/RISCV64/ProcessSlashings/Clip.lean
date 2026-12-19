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
def clipLog (e : Env) (_a : Args) : List Event := [
    quiet e 336]


theorem runClip (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.mode 336 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000))
    (g12 : s.reg 12 = addr (bal xs idx)) :
    ∃ v t, Ready e a.mode 340 v t ∧
      Segment e u s v t (clipLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a idx) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) ∧
      t.reg 12 = addr (bal xs idx) ∧
      t.reg 5 = addr (bal xs idx) := by
  let s336 := s
  have h336 : Ready e a.mode 336 u s336 := h
  have k336 : Held e s336 := keep
  have b336 : s336.mem = s.mem := rfl
  obtain ⟨u340,s340,h340,p336,z336⟩ := writeReg h336 (by decide) (by decide) (addi 5 12 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode336 a.mode _ h336.board) (lantern_store_size.retireAddi _ _ h336.agree h336.board 5 12 0) rfl 5 (by decide)
    (s336.reg 12 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h336.pc,h336.sp,rfl,rfl⟩)
  have x336 : s340.reg 5 = addr (bal xs idx) := by rw [z336.value,g12];exact BitVec.add_zero _
  have m336 := z336.mem
  have k340 := k336.put z336 (by unfold Guard;decide)
  have b340 : s340.mem = s.mem := by rw [m336]
  exact ⟨_,
    _,
    h340,
    p336,
    b340,
    k340,
    (by rw [z336.other 13 (by decide), g13]),
    (by rw [z336.other 11 (by decide), g11]),
    (by rw [z336.other 14 (by decide), g14]),
    (by rw [z336.other 10 (by decide), g10]),
    (by rw [z336.other 15 (by decide), g15]),
    (by rw [z336.other 16 (by decide), g16]),
    (by rw [z336.other 17 (by decide), g17]),
    (by rw [z336.other 28 (by decide), g28]),
    (by rw [z336.other 12 (by decide), g12]),
    x336⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
