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

def balanceLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 252 false (source a idx+72) 8,
    quiet e 256]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.builders)
    (h : Ready e a.preset 252 u s)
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
    (g13 : s.reg 13 = addr (source a idx)) :
    ∃ v t, Ready e a.preset (if balance m a idx ≤ sum.toNat then 496 else 260) v t ∧
      Segment e u s v t (balanceLog e a idx) ∧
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
      t.reg 13 = addr (source a idx) ∧
      t.reg 5 = addr (balance m a idx) := by
  let s252 := s
  have h252 : Ready e a.preset 252 u s252 := h
  have k252 : Held e s252 := keep
  have b252 : s252.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u256,s256,h256,p252,z252⟩ := load8 h252 (by decide) (by decide)
    5 (by decide) 13 72 (by generalize a.preset = pr; cases pr <;> decide) (decode252 a.preset _ h252.board) (source a idx+72) (itemAligned he hi (off:=72) (by decide) (by decide)).fit (itemAligned he hi (off:=72) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemAligned he hi (off:=72) (by decide) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (source a idx) 72).symm)
  have x252 : s256.reg 5 = addr (balance m a idx) :=
    z252.value.trans (congrArg addr (show readLE s252.mem (source a idx+72) 8 = balance m a idx from by rw [b252];exact (read.read he (itemAligned he hi (off:=72) (by decide) (by decide)).toInput).trans rfl))
  have m252 := z252.mem
  have k256 := k252.put z252 (by unfold Guard;decide)
  have b256 : s256.mem = s.mem := by rw [m252]
  obtain ⟨u260,s260,h260,p256,m256,r256⟩ := jump256 h256 (balance m a idx ≤ sum.toNat) (by rw [z252.other 11 (by decide),g11,addrVal (UInt64.toNat_lt _),x252,addrVal (show balance m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have k260 : Held e s260 := fun d hd ne => (r256 _).trans (k256 d hd ne)
  have b260 : s260.mem = s.mem := by rw [m256];exact b256
  exact ⟨_,
    _,
    h260,
    (p252.join p256),
    b260,
    k260,
    (by rw [r256 10, z252.other 10 (by decide), g10]),
    (by rw [r256 12, z252.other 12 (by decide), g12]),
    (by rw [r256 14, z252.other 14 (by decide), g14]),
    (by rw [r256 28, z252.other 28 (by decide), g28]),
    (by rw [r256 31, z252.other 31 (by decide), g31]),
    (by rw [r256 6, z252.other 6 (by decide), g6]),
    (by rw [r256 7, z252.other 7 (by decide), g7]),
    (by rw [r256 29, z252.other 29 (by decide), g29]),
    (by rw [r256 30, z252.other 30 (by decide), g30]),
    (by rw [r256 15, z252.other 15 (by decide), g15]),
    (by rw [r256 17, z252.other 17 (by decide), g17]),
    (by rw [r256 11, z252.other 11 (by decide), g11]),
    (by rw [r256 13, z252.other 13 (by decide), g13]),
    (by rw [r256 5, x252])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
