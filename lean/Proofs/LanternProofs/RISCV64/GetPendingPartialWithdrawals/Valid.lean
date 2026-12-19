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

def validLog (e : Env) (a : Args) (k : Nat) : List Event := [
    rwEvent e 140 false (pending a k) 8,
    quiet e 144]


theorem runValid (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hq : k < a.queued)
    (h : Ready e a.mode 140 u s)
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
    ∃ v t, Ready e a.mode (if a.validators ≤ target m a k then 612 else 148) v t ∧
      Segment e u s v t (validLog e a k) ∧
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
      t.reg 17 = addr (target m a k) := by
  let s140 := s
  have h140 : Ready e a.mode 140 u s140 := h
  have k140 : Held e s140 := keep
  have b140 : s140.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u144,s144,h144,p140,z140⟩ := load8 h140 (by decide) (by decide)
    17 (by decide) 15 0 (by generalize a.mode = pr; cases pr <;> decide) (decode140 a.mode _ h140.board) (pending a k) (pendingSpan he hq (off:=0) (by decide) (by decide)).fit (pendingSpan he hq (off:=0) (by decide) (by decide)).aligned
    (fun q hrd => by rw [← ha.1.read]; exact ha.2.readPerm q ((pendingSpan he hq (off:=0) (by decide) (by decide)).rd q hrd))
    (by rw [g15];exact BitVec.add_zero _)
  have x140 : s144.reg 17 = addr (target m a k) :=
    z140.value.trans (congrArg addr (show readLE s140.mem (pending a k) 8 = target m a k from by rw [b140];exact (read.read he (pendingSpan he hq (off:=0) (by decide) (by decide)).toInput).trans rfl))
  have m140 := z140.mem
  have k144 := k140.put z140 (by unfold Guard;decide)
  have b144 : s144.mem = s.mem := by rw [m140]
  obtain ⟨u148,s148,h148,p144,m144,r144⟩ := jump144 h144 (a.validators ≤ target m a k) (by rw [x140,addrVal (show target m a k < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),z140.other 7 (by decide),g7,addrVal he.validatorsLt])
  have k148 : Held e s148 := fun d hd ne => (r144 _).trans (k144 d hd ne)
  have b148 : s148.mem = s.mem := by rw [m144];exact b144
  exact ⟨_,
    _,
    h148,
    (p140.join p144),
    b148,
    k148,
    (by rw [r144 10, z140.other 10 (by decide), g10]),
    (by rw [r144 12, z140.other 12 (by decide), g12]),
    (by rw [r144 14, z140.other 14 (by decide), g14]),
    (by rw [r144 28, z140.other 28 (by decide), g28]),
    (by rw [r144 31, z140.other 31 (by decide), g31]),
    (by rw [r144 6, z140.other 6 (by decide), g6]),
    (by rw [r144 7, z140.other 7 (by decide), g7]),
    (by rw [r144 29, z140.other 29 (by decide), g29]),
    (by rw [r144 30, z140.other 30 (by decide), g30]),
    (by rw [r144 15, z140.other 15 (by decide), g15]),
    (by rw [r144 17, x140])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
