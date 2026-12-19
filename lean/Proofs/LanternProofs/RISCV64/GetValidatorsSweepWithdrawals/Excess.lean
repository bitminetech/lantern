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

def excessLog (e : Env) (_a : Args) : List Event := [
    quiet e 344]


theorem runExcess (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a.mode 344 u s)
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
    ∃ v t, Ready e a.mode (if amount.toNat ≤ ceilingAt m a idx then 584 else 348) v t ∧
      Segment e u s v t (excessLog e a) ∧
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
      t.reg 11 = addr (amount.toNat) ∧
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (ceilingAt m a idx) := by
  let s344 := s
  have h344 : Ready e a.mode 344 u s344 := h
  have k344 : Held e s344 := keep
  have b344 : s344.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u348,s348,h348,p344,m344,r344⟩ := jump344 h344 (amount.toNat ≤ ceilingAt m a idx) (by rw [g16,addrVal (capLt _ _ _),g11,addrVal (UInt64.toNat_lt _)])
  have k348 : Held e s348 := fun d hd ne => (r344 _).trans (k344 d hd ne)
  have b348 : s348.mem = s.mem := by rw [m344]
  exact ⟨_,
    _,
    h348,
    p344,
    b348,
    k348,
    (by rw [r344 10, g10]),
    (by rw [r344 12, g12]),
    (by rw [r344 14, g14]),
    (by rw [r344 28, g28]),
    (by rw [r344 31, g31]),
    (by rw [r344 6, g6]),
    (by rw [r344 7, g7]),
    (by rw [r344 29, g29]),
    (by rw [r344 30, g30]),
    (by rw [r344 15, g15]),
    (by rw [r344 17, g17]),
    (by rw [r344 11, g11]),
    (by rw [r344 13, g13]),
    (by rw [r344 16, g16])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
