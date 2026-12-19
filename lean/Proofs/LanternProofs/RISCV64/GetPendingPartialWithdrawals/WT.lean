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

def wtLog (e : Env) (_a : Args) : List Event := [
    quiet e 204]


theorem runWT (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e a.mode 204 u s)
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
    (g13 : s.reg 13 = addr (dest a j))
    (g16 : s.reg 16 = addr (n)) :
    ∃ v t, Ready e a.mode (if n = 0 then 240 else 208) v t ∧
      Segment e u s v t (wtLog e a) ∧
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
      t.reg 13 = addr (dest a j) ∧
      t.reg 16 = addr (n) := by
  let s204 := s
  have h204 : Ready e a.mode 204 u s204 := h
  have k204 : Held e s204 := keep
  have b204 : s204.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u208,s208,h208,p204,m204,r204⟩ := jump204 h204 (n = 0) (by rw [g16,show s204.reg 0 = 0 from rfl];exact addrZero hn)
  have k208 : Held e s208 := fun d hd ne => (r204 _).trans (k204 d hd ne)
  have b208 : s208.mem = s.mem := by rw [m204]
  exact ⟨_,
    _,
    h208,
    p204,
    b208,
    k208,
    (by rw [r204 10, g10]),
    (by rw [r204 12, g12]),
    (by rw [r204 14, g14]),
    (by rw [r204 28, g28]),
    (by rw [r204 31, g31]),
    (by rw [r204 6, g6]),
    (by rw [r204 7, g7]),
    (by rw [r204 29, g29]),
    (by rw [r204 30, g30]),
    (by rw [r204 15, g15]),
    (by rw [r204 17, g17]),
    (by rw [r204 11, g11]),
    (by rw [r204 13, g13]),
    (by rw [r204 16, g16])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
