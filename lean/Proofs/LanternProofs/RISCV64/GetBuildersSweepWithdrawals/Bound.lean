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

def boundLog (e : Env) (a : Args) : List Event := [
    rwEvent e 88 false (a.out+8) 8,
    quiet e 92]


theorem runBound (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.preset 88 u s)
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
    ∃ v t, Ready e a.preset (if maximum a ≤ k then 524 else 96) v t ∧
      Segment e u s v t (boundLog e a) ∧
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
      t.reg 5 = addr (k) := by
  let s88 := s
  have h88 : Ready e a.preset 88 u s88 := h
  have k88 : Held e s88 := keep
  have b88 : s88.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u92,s92,h92,p88,z88⟩ := load8 h88 (by decide) (by decide)
    5 (by decide) 14 8 (by generalize a.preset = pr; cases pr <;> decide) (decode88 a.preset _ h88.board) (a.out+8) (outSpan he (off:=8) (by decide) (by decide)).fit ((outSpan he (off:=8) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=8) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 8).symm)
  have x88 : s92.reg 5 = addr (k) :=
    z88.value.trans (congrArg addr (show readLE s88.mem (a.out+8) 8 = k from by rw [b88];exact pub.done.2))
  have m88 := z88.mem
  have k92 := k88.put z88 (by unfold Guard;decide)
  have b92 : s92.mem = s.mem := by rw [m88]
  obtain ⟨u96,s96,h96,p92,m92,r92⟩ := jump92 h92 (maximum a ≤ k) (by rw [x88,addrVal hk,z88.other 29 (by decide),g29,addrVal (maxLt a)])
  have k96 : Held e s96 := fun d hd ne => (r92 _).trans (k92 d hd ne)
  have b96 : s96.mem = s.mem := by rw [m92];exact b92
  exact ⟨_,
    _,
    h96,
    (p88.join p92),
    b96,
    k96,
    (by rw [r92 10, z88.other 10 (by decide), g10]),
    (by rw [r92 12, z88.other 12 (by decide), g12]),
    (by rw [r92 14, z88.other 14 (by decide), g14]),
    (by rw [r92 28, z88.other 28 (by decide), g28]),
    (by rw [r92 31, z88.other 31 (by decide), g31]),
    (by rw [r92 6, z88.other 6 (by decide), g6]),
    (by rw [r92 7, z88.other 7 (by decide), g7]),
    (by rw [r92 29, z88.other 29 (by decide), g29]),
    (by rw [r92 30, z88.other 30 (by decide), g30]),
    (by rw [r92 15, z88.other 15 (by decide), g15]),
    (by rw [r92 5, x88])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
