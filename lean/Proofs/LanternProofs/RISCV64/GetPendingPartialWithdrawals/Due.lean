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

def dueLog (e : Env) (a : Args) (k : Nat) : List Event := [
    rwEvent e 132 false (pending a k+16) 8,
    quiet e 136]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hq : k < a.queued)
    (h : Ready e a.mode 132 u s)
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
    (g15 : s.reg 15 = addr (pending a k)) :
    ∃ v t, Ready e a.mode (if epoch a < readyAt m a k then 588 else 140) v t ∧
      Segment e u s v t (dueLog e a k) ∧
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
      t.reg 15 = addr (pending a k) := by
  let s132 := s
  have h132 : Ready e a.mode 132 u s132 := h
  have k132 : Held e s132 := keep
  have b132 : s132.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u136,s136,h136,p132,z132⟩ := load8 h132 (by decide) (by decide)
    5 (by decide) 15 16 (by generalize a.mode = pr; cases pr <;> decide) (decode132 a.mode _ h132.board) (pending a k+16) (pendingSpan he hq (off:=16) (by decide) (by decide)).fit (pendingSpan he hq (off:=16) (by decide) (by decide)).aligned
    (fun q hrd => by rw [← ha.1.read]; exact ha.2.readPerm q ((pendingSpan he hq (off:=16) (by decide) (by decide)).rd q hrd))
    (by rw [g15];exact (BitVec.ofNat_add (pending a k) 16).symm)
  have x132 : s136.reg 5 = addr (readyAt m a k) :=
    z132.value.trans (congrArg addr (show readLE s132.mem (pending a k+16) 8 = readyAt m a k from by rw [b132];exact (read.read he (pendingSpan he hq (off:=16) (by decide) (by decide)).toInput).trans rfl))
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : s136.mem = s.mem := by rw [m132]
  obtain ⟨u140,s140,h140,p136,m136,r136⟩ := jump136 h136 (epoch a < readyAt m a k) (by rw [z132.other 30 (by decide),g30,addrVal (clockLt he),x132,addrVal (show readyAt m a k < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have k140 : Held e s140 := fun d hd ne => (r136 _).trans (k136 d hd ne)
  have b140 : s140.mem = s.mem := by rw [m136];exact b136
  exact ⟨_,
    _,
    h140,
    (p132.join p136),
    b140,
    k140,
    (by rw [r136 10, z132.other 10 (by decide), g10]),
    (by rw [r136 12, z132.other 12 (by decide), g12]),
    (by rw [r136 14, z132.other 14 (by decide), g14]),
    (by rw [r136 28, z132.other 28 (by decide), g28]),
    (by rw [r136 31, z132.other 31 (by decide), g31]),
    (by rw [r136 6, z132.other 6 (by decide), g6]),
    (by rw [r136 7, z132.other 7 (by decide), g7]),
    (by rw [r136 29, z132.other 29 (by decide), g29]),
    (by rw [r136 30, z132.other 30 (by decide), g30]),
    (by rw [r136 15, z132.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
