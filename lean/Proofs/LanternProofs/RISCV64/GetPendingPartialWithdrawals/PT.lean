import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetPendingPartialWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def ptLog (e : Env) (_a : Args) : List Event := [
    quiet e 160]


theorem runPT (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e a.mode 160 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (a.queued))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (pending a k))
    (g17 : s.reg 17 = addr (idx))
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (cursor a j))
    (g16 : s.reg 16 = addr (n)) :
    ∃ v t, Ready e a.mode (if n = 0 then 196 else 164) v t ∧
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
      t.reg 29 = addr (a.queued) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (pending a k) ∧
      t.reg 17 = addr (idx) ∧
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 13 = addr (cursor a j) ∧
      t.reg 16 = addr (n) := by
  let s160 := s
  have h160 : Ready e a.mode 160 u s160 := h
  have k160 : Held e s160 := keep
  have b160 : s160.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u164,s164,h164,p160,m160,r160⟩ := jump160 h160 (n = 0) (by rw [g16,show s160.reg 0 = 0 from rfl];exact addrZero hn)
  have k164 : Held e s164 := fun d hd ne => (r160 _).trans (k160 d hd ne)
  have b164 : s164.mem = s.mem := by rw [m160]
  exact ⟨_,
    _,
    h164,
    p160,
    b164,
    k164,
    (by rw [r160 10, g10]),
    (by rw [r160 12, g12]),
    (by rw [r160 14, g14]),
    (by rw [r160 28, g28]),
    (by rw [r160 31, g31]),
    (by rw [r160 6, g6]),
    (by rw [r160 7, g7]),
    (by rw [r160 29, g29]),
    (by rw [r160 30, g30]),
    (by rw [r160 15, g15]),
    (by rw [r160 17, g17]),
    (by rw [r160 11, g11]),
    (by rw [r160 13, g13]),
    (by rw [r160 16, g16])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
