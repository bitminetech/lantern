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

def wtLog (e : Env) (_a : Args) : List Event := [
    quiet e 184]


theorem runWT (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e a.preset 184 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.builders))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (dest a j))
    (g16 : s.reg 16 = addr (n)) :
    ∃ v t, Ready e a.preset (if n = 0 then 220 else 188) v t ∧
      Segment e u s v t (wtLog e a) ∧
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
      t.reg 15 = addr (idx) ∧
      t.reg 17 = addr ((named idx).toNat) ∧
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 13 = addr (dest a j) ∧
      t.reg 16 = addr (n) := by
  let s184 := s
  have h184 : Ready e a.preset 184 u s184 := h
  have k184 : Held e s184 := keep
  have b184 : s184.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u188,s188,h188,p184,m184,r184⟩ := jump184 h184 (n = 0) (by rw [g16,show s184.reg 0 = 0 from rfl];exact addrZero hn)
  have k188 : Held e s188 := fun d hd ne => (r184 _).trans (k184 d hd ne)
  have b188 : s188.mem = s.mem := by rw [m184]
  exact ⟨_,
    _,
    h188,
    p184,
    b188,
    k188,
    (by rw [r184 10, g10]),
    (by rw [r184 12, g12]),
    (by rw [r184 14, g14]),
    (by rw [r184 28, g28]),
    (by rw [r184 31, g31]),
    (by rw [r184 6, g6]),
    (by rw [r184 7, g7]),
    (by rw [r184 29, g29]),
    (by rw [r184 30, g30]),
    (by rw [r184 15, g15]),
    (by rw [r184 17, g17]),
    (by rw [r184 11, g11]),
    (by rw [r184 13, g13]),
    (by rw [r184 16, g16])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
