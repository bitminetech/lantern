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
def storesumLog (e : Env) (_a : Args) : List Event := [
    quiet e 152]


theorem runStoreSum (_ha : admitted e m a) (_he : Entry m a)
    (_hi : idx < window a.preset)
    (h : Ready e a.mode 152 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a))
    (g14 : s.reg 14 = addr (window a.preset - idx))
    (g11 : s.reg 11 = addr (slash a idx))
    (g6 : s.reg 6 = addr (acc+(a.slashes idx).toNat))
    (_g5 : s.reg 5 = addr (acc)) :
    ∃ v t, Ready e a.mode 156 v t ∧
      Segment e u s v t (storesumLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (stake a) ∧
      t.reg 14 = addr (window a.preset - idx) ∧
      t.reg 11 = addr (slash a idx) ∧
      t.reg 5 = addr (acc+(a.slashes idx).toNat) := by
  let s152 := s
  have h152 : Ready e a.mode 152 u s152 := h
  have k152 : Held e s152 := keep
  have b152 : s152.mem = s.mem := rfl
  obtain ⟨u156,s156,h156,p152,z152⟩ := writeReg h152 (by decide) (by decide) (addi 5 6 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode152 a.mode _ h152.board) (lantern_store_size.retireAddi _ _ h152.agree h152.board 5 6 0) rfl 5 (by decide)
    (s152.reg 6 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
  have x152 : s156.reg 5 = addr (acc+(a.slashes idx).toNat) := by rw [z152.value,g6];exact BitVec.add_zero _
  have m152 := z152.mem
  have k156 := k152.put z152 (by unfold Guard;decide)
  have b156 : s156.mem = s.mem := by rw [m152]
  exact ⟨_,
    _,
    h156,
    p152,
    b156,
    k156,
    (by rw [z152.other 10 (by decide), g10]),
    (by rw [z152.other 13 (by decide), g13]),
    (by rw [z152.other 7 (by decide), g7]),
    (by rw [z152.other 17 (by decide), g17]),
    (by rw [z152.other 14 (by decide), g14]),
    (by rw [z152.other 11 (by decide), g11]),
    x152⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
