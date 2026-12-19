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

def dueLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 292 false (source a idx+120) 8,
    quiet e 296]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (hi : idx < a.validators)
    (h : Ready e a.mode 292 u s)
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
    (g13 : s.reg 13 = addr (source a idx)) :
    ∃ v t, Ready e a.mode (if epoch a < due m a idx then 308 else 300) v t ∧
      Segment e u s v t (dueLog e a idx) ∧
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
      t.reg 13 = addr (source a idx) := by
  let s292 := s
  have h292 : Ready e a.mode 292 u s292 := h
  have k292 : Held e s292 := keep
  have b292 : s292.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u296,s296,h296,p292,z292⟩ := load8 h292 (by decide) (by decide)
    5 (by decide) 13 120 (by generalize a.mode = pr; cases pr <;> decide) (decode292 a.mode _ h292.board) (source a idx+120) (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemAligned he hi (off:=120) (by decide) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (source a idx) 120).symm)
  have x292 : s296.reg 5 = addr (due m a idx) :=
    z292.value.trans (congrArg addr (show readLE s292.mem (source a idx+120) 8 = due m a idx from by rw [b292];exact (read.read he (itemAligned he hi (off:=120) (by decide) (by decide)).toInput).trans rfl))
  have m292 := z292.mem
  have k296 := k292.put z292 (by unfold Guard;decide)
  have b296 : s296.mem = s.mem := by rw [m292]
  obtain ⟨u300,s300,h300,p296,m296,r296⟩ := jump296 h296 (epoch a < due m a idx) (by rw [z292.other 30 (by decide),g30,addrVal (clockLt he),x292,addrVal (show due m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have k300 : Held e s300 := fun d hd ne => (r296 _).trans (k296 d hd ne)
  have b300 : s300.mem = s.mem := by rw [m296];exact b296
  exact ⟨_,
    _,
    h300,
    (p292.join p296),
    b300,
    k300,
    (by rw [r296 10, z292.other 10 (by decide), g10]),
    (by rw [r296 12, z292.other 12 (by decide), g12]),
    (by rw [r296 14, z292.other 14 (by decide), g14]),
    (by rw [r296 28, z292.other 28 (by decide), g28]),
    (by rw [r296 31, z292.other 31 (by decide), g31]),
    (by rw [r296 6, z292.other 6 (by decide), g6]),
    (by rw [r296 7, z292.other 7 (by decide), g7]),
    (by rw [r296 29, z292.other 29 (by decide), g29]),
    (by rw [r296 30, z292.other 30 (by decide), g30]),
    (by rw [r296 15, z292.other 15 (by decide), g15]),
    (by rw [r296 17, z292.other 17 (by decide), g17]),
    (by rw [r296 11, z292.other 11 (by decide), g11]),
    (by rw [r296 13, z292.other 13 (by decide), g13])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
