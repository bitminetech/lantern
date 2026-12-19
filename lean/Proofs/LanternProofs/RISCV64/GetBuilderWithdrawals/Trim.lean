import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def trimLog (e : Env) (_a : Args) : List Event := [
    quiet e 36]


theorem runTrim (_ha : admitted e m a)
    (h : Ready e a.preset 36 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.number))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (field a))
    (g14 : s.reg 14 = addr (a.queued)) :
    ∃ v t, Ready e a.preset 40 v t ∧
      Segment e u s v t (trimLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.number) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (field a) ∧
      t.reg 12 = addr (a.queued) := by
  let s36 := s
  have h36 : Ready e a.preset 36 u s36 := h
  have k36 : Held e s36 := keep
  have b36 : s36.mem = m := orig
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by decide) (by decide) (addi 12 14 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode36 a.preset _ h36.board) (lantern_store_size.retireAddi _ _ h36.agree h36.board 12 14 0) rfl 12 (by decide)
    (s36.reg 14 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have x36 : s40.reg 12 = addr (a.queued) := by rw [z36.value,g14];exact BitVec.add_zero _
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : s40.mem = m := by rw [m36];exact b36
  exact ⟨_,
    _,
    h40,
    p36,
    b40,
    k40,
    (by rw [z36.other 10 (by decide), g10]),
    (by rw [z36.other 11 (by decide), g11]),
    (by rw [z36.other 13 (by decide), g13]),
    (by rw [z36.other 15 (by decide), g15]),
    x36⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
