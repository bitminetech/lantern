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

def excessLog (e : Env) (_a : Args) : List Event := [
    quiet e 316]


theorem runExcess (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a.mode 316 u s)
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
    (g11 : s.reg 11 = addr (amount.toNat))
    (g13 : s.reg 13 = addr (source a idx))
    (g16 : s.reg 16 = addr (32000000000)) :
    ∃ v t, Ready e a.mode (if amount.toNat ≤ 32000000000 then 568 else 320) v t ∧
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
      t.reg 29 = addr (a.queued) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (pending a k) ∧
      t.reg 17 = addr (idx) ∧
      t.reg 11 = addr (amount.toNat) ∧
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (32000000000) := by
  let s316 := s
  have h316 : Ready e a.mode 316 u s316 := h
  have k316 : Held e s316 := keep
  have b316 : s316.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u320,s320,h320,p316,m316,r316⟩ := jump316 h316 (amount.toNat ≤ 32000000000) (by rw [g16,addrVal (by decide : 32000000000 < 2^64),g11,addrVal (UInt64.toNat_lt _)])
  have k320 : Held e s320 := fun d hd ne => (r316 _).trans (k316 d hd ne)
  have b320 : s320.mem = s.mem := by rw [m316]
  exact ⟨_,
    _,
    h320,
    p316,
    b320,
    k320,
    (by rw [r316 10, g10]),
    (by rw [r316 12, g12]),
    (by rw [r316 14, g14]),
    (by rw [r316 28, g28]),
    (by rw [r316 31, g31]),
    (by rw [r316 6, g6]),
    (by rw [r316 7, g7]),
    (by rw [r316 29, g29]),
    (by rw [r316 30, g30]),
    (by rw [r316 15, g15]),
    (by rw [r316 17, g17]),
    (by rw [r316 11, g11]),
    (by rw [r316 13, g13]),
    (by rw [r316 16, g16])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
