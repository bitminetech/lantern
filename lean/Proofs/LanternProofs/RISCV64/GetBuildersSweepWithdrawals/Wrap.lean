import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuildersSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def wrapLog (e : Env) (_a : Args) : List Event := [
    quiet e 504]


theorem runWrap (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.preset 504 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.builders))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a)) :
    ∃ v t, Ready e a.preset 508 v t ∧
      Segment e u s v t (wrapLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.builders) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (0) := by
  let s504 := s
  have h504 : Ready e a.preset 504 u s504 := h
  have k504 : Held e s504 := keep
  have b504 : s504.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u508,s508,h508,p504,z504⟩ := writeReg h504 (by decide) (by decide) (addi 15 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode504 a.preset _ h504.board) (lantern_store_size.retireAddi _ _ h504.agree h504.board 15 0 0) rfl 15 (by decide)
    (s504.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h504.pc,h504.sp,rfl,rfl⟩)
  have x504 : s508.reg 15 = addr (0) := by rw [z504.value,show s504.reg 0 = 0 from rfl];rfl
  have m504 := z504.mem
  have k508 := k504.put z504 (by unfold Guard;decide)
  have b508 : s508.mem = s.mem := by rw [m504]
  exact ⟨_,
    _,
    h508,
    p504,
    b508,
    k508,
    (by rw [z504.other 10 (by decide), g10]),
    (by rw [z504.other 12 (by decide), g12]),
    (by rw [z504.other 14 (by decide), g14]),
    (by rw [z504.other 28 (by decide), g28]),
    (by rw [z504.other 31 (by decide), g31]),
    (by rw [z504.other 6 (by decide), g6]),
    (by rw [z504.other 7 (by decide), g7]),
    (by rw [z504.other 29 (by decide), g29]),
    (by rw [z504.other 30 (by decide), g30]),
    x504⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
