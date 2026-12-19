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

def effectivetestLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 336 false (source a idx+80) 8,
    quiet e 340]


theorem runEffectiveTest (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (hi : idx < a.validators)
    (h : Ready e a.mode 336 u s)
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
    ∃ v t, Ready e a.mode (if effective m a idx ≠ ceilingAt m a idx then 584 else 344) v t ∧
      Segment e u s v t (effectivetestLog e a idx) ∧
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
  let s336 := s
  have h336 : Ready e a.mode 336 u s336 := h
  have k336 : Held e s336 := keep
  have b336 : s336.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u340,s340,h340,p336,z336⟩ := load8 h336 (by decide) (by decide)
    5 (by decide) 13 80 (by generalize a.mode = pr; cases pr <;> decide) (decode336 a.mode _ h336.board) (source a idx+80) (itemAligned he hi (off:=80) (by decide) (by decide)).fit (itemAligned he hi (off:=80) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemAligned he hi (off:=80) (by decide) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (source a idx) 80).symm)
  have x336 : s340.reg 5 = addr (effective m a idx) :=
    z336.value.trans (congrArg addr (show readLE s336.mem (source a idx+80) 8 = effective m a idx from by rw [b336];exact (read.read he (itemAligned he hi (off:=80) (by decide) (by decide)).toInput).trans rfl))
  have m336 := z336.mem
  have k340 := k336.put z336 (by unfold Guard;decide)
  have b340 : s340.mem = s.mem := by rw [m336]
  obtain ⟨u344,s344,h344,p340,m340,r340⟩ := jump340 h340 (effective m a idx ≠ ceilingAt m a idx) (by rw [z336.other 16 (by decide),g16,x336];exact (not_congr (sameAddr (capLt m a idx) (GetIndexForNewBuilder.u64At_lt _ _))).trans ne_comm)
  have k344 : Held e s344 := fun d hd ne => (r340 _).trans (k340 d hd ne)
  have b344 : s344.mem = s.mem := by rw [m340];exact b340
  exact ⟨_,
    _,
    h344,
    (p336.join p340),
    b344,
    k344,
    (by rw [r340 10, z336.other 10 (by decide), g10]),
    (by rw [r340 12, z336.other 12 (by decide), g12]),
    (by rw [r340 14, z336.other 14 (by decide), g14]),
    (by rw [r340 28, z336.other 28 (by decide), g28]),
    (by rw [r340 31, z336.other 31 (by decide), g31]),
    (by rw [r340 6, z336.other 6 (by decide), g6]),
    (by rw [r340 7, z336.other 7 (by decide), g7]),
    (by rw [r340 29, z336.other 29 (by decide), g29]),
    (by rw [r340 30, z336.other 30 (by decide), g30]),
    (by rw [r340 15, z336.other 15 (by decide), g15]),
    (by rw [r340 17, z336.other 17 (by decide), g17]),
    (by rw [r340 11, z336.other 11 (by decide), g11]),
    (by rw [r340 13, z336.other 13 (by decide), g13]),
    (by rw [r340 16, z336.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
