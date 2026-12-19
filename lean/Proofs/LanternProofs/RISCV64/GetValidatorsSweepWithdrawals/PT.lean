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

def ptLog (e : Env) (_a : Args) : List Event := [
    quiet e 148]


theorem runPT (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e a.mode 148 u s)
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
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (cursor a j))
    (g16 : s.reg 16 = addr (n)) :
    ∃ v t, Ready e a.mode (if n = 0 then 184 else 152) v t ∧
      Segment e u s v t (ptLog e a) ∧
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
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 13 = addr (cursor a j) ∧
      t.reg 16 = addr (n) := by
  let s148 := s
  have h148 : Ready e a.mode 148 u s148 := h
  have k148 : Held e s148 := keep
  have b148 : s148.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u152,s152,h152,p148,m148,r148⟩ := jump148 h148 (n = 0) (by rw [g16,show s148.reg 0 = 0 from rfl];exact addrZero hn)
  have k152 : Held e s152 := fun d hd ne => (r148 _).trans (k148 d hd ne)
  have b152 : s152.mem = s.mem := by rw [m148]
  exact ⟨_,
    _,
    h152,
    p148,
    b152,
    k152,
    (by rw [r148 10, g10]),
    (by rw [r148 12, g12]),
    (by rw [r148 14, g14]),
    (by rw [r148 28, g28]),
    (by rw [r148 31, g31]),
    (by rw [r148 6, g6]),
    (by rw [r148 7, g7]),
    (by rw [r148 29, g29]),
    (by rw [r148 30, g30]),
    (by rw [r148 15, g15]),
    (by rw [r148 17, g17]),
    (by rw [r148 11, g11]),
    (by rw [r148 13, g13]),
    (by rw [r148 16, g16])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
