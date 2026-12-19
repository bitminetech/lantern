import LanternProofs.ValidatorSweepMatching
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def wrapLog (e : Env) (_a : Args) : List Event := [
    quiet e 592]


theorem runWrap (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 592 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a)) :
    ∃ v t, Ready e a.mode 596 v t ∧
      Segment e u s v t (wrapLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.validators) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (0) := by
  let s592 := s
  have h592 : Ready e a.mode 592 u s592 := h
  have k592 : Held e s592 := keep
  have b592 : s592.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u596,s596,h596,p592,z592⟩ := writeReg h592 (by decide) (by decide) (addi 15 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode592 a.mode _ h592.board) (lantern_store_size.retireAddi _ _ h592.agree h592.board 15 0 0) rfl 15 (by decide)
    (s592.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h592.pc,h592.sp,rfl,rfl⟩)
  have x592 : s596.reg 15 = addr (0) := by rw [z592.value,show s592.reg 0 = 0 from rfl];rfl
  have m592 := z592.mem
  have k596 := k592.put z592 (by unfold Guard;decide)
  have b596 : s596.mem = s.mem := by rw [m592]
  exact ⟨_,
    _,
    h596,
    p592,
    b596,
    k596,
    (by rw [z592.other 10 (by decide), g10]),
    (by rw [z592.other 12 (by decide), g12]),
    (by rw [z592.other 14 (by decide), g14]),
    (by rw [z592.other 28 (by decide), g28]),
    (by rw [z592.other 31 (by decide), g31]),
    (by rw [z592.other 6 (by decide), g6]),
    (by rw [z592.other 7 (by decide), g7]),
    (by rw [z592.other 29 (by decide), g29]),
    (by rw [z592.other 30 (by decide), g30]),
    x592⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
