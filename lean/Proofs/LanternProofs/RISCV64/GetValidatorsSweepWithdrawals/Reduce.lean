import LanternProofs.ValidatorSweepAmounts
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

def reduceLog (e : Env) (_a : Args) : List Event := [
    quiet e 348]


theorem runReduce (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (more : ceilingAt m a idx < amount.toNat)
    (h : Ready e a.mode 348 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (amount.toNat))
    (g13 : s.reg 13 = addr (source a idx))
    (g16 : s.reg 16 = addr (ceilingAt m a idx)) :
    ∃ v t, Ready e a.mode 352 v t ∧
      Segment e u s v t (reduceLog e a) ∧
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
      t.reg 15 = addr (idx) ∧
      t.reg 17 = addr ((named idx).toNat) ∧
      t.reg 11 = addr ((amount-UInt64.ofNat (ceilingAt m a idx)).toNat) ∧
      t.reg 13 = addr (source a idx) := by
  let s348 := s
  have h348 : Ready e a.mode 348 u s348 := h
  have k348 : Held e s348 := keep
  have b348 : s348.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u352,s352,h352,p348,z348⟩ := writeReg h348 (by decide) (by decide) (alu 11 11 16 .SUB)
    (by generalize a.mode = pr; cases pr <;> decide) (decode348 a.mode _ h348.board) (lantern_validator_room.retireSub _ _ h348.agree h348.board 11 11 16) rfl 11 (by decide)
    (s348.reg 11 - s348.reg 16) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h348.pc,h348.sp,rfl,rfl⟩)
  have x348 : s352.reg 11 = addr ((amount-UInt64.ofNat (ceilingAt m a idx)).toNat) := by rw [z348.value,g11,g16];exact lessWord more
  have m348 := z348.mem
  have k352 := k348.put z348 (by unfold Guard;decide)
  have b352 : s352.mem = s.mem := by rw [m348]
  exact ⟨_,
    _,
    h352,
    p348,
    b352,
    k352,
    (by rw [z348.other 10 (by decide), g10]),
    (by rw [z348.other 12 (by decide), g12]),
    (by rw [z348.other 14 (by decide), g14]),
    (by rw [z348.other 28 (by decide), g28]),
    (by rw [z348.other 31 (by decide), g31]),
    (by rw [z348.other 6 (by decide), g6]),
    (by rw [z348.other 7 (by decide), g7]),
    (by rw [z348.other 29 (by decide), g29]),
    (by rw [z348.other 30 (by decide), g30]),
    (by rw [z348.other 15 (by decide), g15]),
    (by rw [z348.other 17 (by decide), g17]),
    x348,
    (by rw [z348.other 13 (by decide), g13])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
