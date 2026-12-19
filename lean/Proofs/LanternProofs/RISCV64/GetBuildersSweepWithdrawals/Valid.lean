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

def validLog (e : Env) (_a : Args) : List Event := [
    quiet e 112]


theorem runValid (_ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hi : idx < 2^64)
    (h : Ready e a.preset 112 u s)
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
    (g15 : s.reg 15 = addr (idx)) :
    ∃ v t, Ready e a.preset (if a.builders ≤ idx then 548 else 116) v t ∧
      Segment e u s v t (validLog e a) ∧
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
      t.reg 15 = addr (idx) := by
  let s112 := s
  have h112 : Ready e a.preset 112 u s112 := h
  have k112 : Held e s112 := keep
  have b112 : s112.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u116,s116,h116,p112,m112,r112⟩ := jump112 h112 (a.builders ≤ idx) (by rw [g15,addrVal hi,g7,addrVal he.buildersLt])
  have k116 : Held e s116 := fun d hd ne => (r112 _).trans (k112 d hd ne)
  have b116 : s116.mem = s.mem := by rw [m112]
  exact ⟨_,
    _,
    h116,
    p112,
    b116,
    k116,
    (by rw [r112 10, g10]),
    (by rw [r112 12, g12]),
    (by rw [r112 14, g14]),
    (by rw [r112 28, g28]),
    (by rw [r112 31, g31]),
    (by rw [r112 6, g6]),
    (by rw [r112 7, g7]),
    (by rw [r112 29, g29]),
    (by rw [r112 30, g30]),
    (by rw [r112 15, g15])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
