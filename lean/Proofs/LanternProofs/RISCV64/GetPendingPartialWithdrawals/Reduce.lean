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

def reduceLog (e : Env) (a : Args) (k : Nat) : List Event := [
    quiet e 320,
    rwEvent e 324 false (pending a k+8) 8,
    quiet e 328]


theorem runReduce (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hq : k < a.queued)
    {amount : UInt64}
    (more : 32000000000 < amount.toNat)
    (h : Ready e a.mode 320 u s)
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
    ∃ v t, Ready e a.mode (if (amount-32000000000).toNat ≤ requested m a k then 336 else 332) v t ∧
      Segment e u s v t (reduceLog e a k) ∧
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
      t.reg 11 = addr ((amount-32000000000).toNat) ∧
      t.reg 13 = addr (source a idx) ∧
      t.reg 5 = addr (requested m a k) := by
  let s320 := s
  have h320 : Ready e a.mode 320 u s320 := h
  have k320 : Held e s320 := keep
  have b320 : s320.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u324,s324,h324,p320,z320⟩ := writeReg h320 (by decide) (by decide) (alu 11 11 16 .SUB)
    (by generalize a.mode = pr; cases pr <;> decide) (decode320 a.mode _ h320.board) (lantern_validator_room.retireSub _ _ h320.agree h320.board 11 11 16) rfl 11 (by decide)
    (s320.reg 11 - s320.reg 16) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h320.pc,h320.sp,rfl,rfl⟩)
  have x320 : s324.reg 11 = addr ((amount-32000000000).toNat) := by rw [z320.value,g11,g16];exact lessWord more
  have m320 := z320.mem
  have k324 := k320.put z320 (by unfold Guard;decide)
  have b324 : s324.mem = s.mem := by rw [m320]
  obtain ⟨u328,s328,h328,p324,z324⟩ := load8 h324 (by decide) (by decide)
    5 (by decide) 15 8 (by generalize a.mode = pr; cases pr <;> decide) (decode324 a.mode _ h324.board) (pending a k+8) (pendingSpan he hq (off:=8) (by decide) (by decide)).fit (pendingSpan he hq (off:=8) (by decide) (by decide)).aligned
    (fun q hrd => by rw [← ha.1.read]; exact ha.2.readPerm q ((pendingSpan he hq (off:=8) (by decide) (by decide)).rd q hrd))
    (by rw [z320.other 15 (by decide),g15];exact (BitVec.ofNat_add (pending a k) 8).symm)
  have x324 : s328.reg 5 = addr (requested m a k) :=
    z324.value.trans (congrArg addr (show readLE s324.mem (pending a k+8) 8 = requested m a k from by rw [b324];exact (read.read he (pendingSpan he hq (off:=8) (by decide) (by decide)).toInput).trans rfl))
  have m324 := z324.mem
  have k328 := k324.put z324 (by unfold Guard;decide)
  have b328 : s328.mem = s.mem := by rw [m324];exact b324
  obtain ⟨u332,s332,h332,p328,m328,r328⟩ := jump328 h328 ((amount-32000000000).toNat ≤ requested m a k) (by rw [x324,addrVal (show requested m a k < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),z324.other 11 (by decide),x320,addrVal (UInt64.toNat_lt _)])
  have k332 : Held e s332 := fun d hd ne => (r328 _).trans (k328 d hd ne)
  have b332 : s332.mem = s.mem := by rw [m328];exact b328
  exact ⟨_,
    _,
    h332,
    ((p320.join p324).join p328),
    b332,
    k332,
    (by rw [r328 10, z324.other 10 (by decide), z320.other 10 (by decide), g10]),
    (by rw [r328 12, z324.other 12 (by decide), z320.other 12 (by decide), g12]),
    (by rw [r328 14, z324.other 14 (by decide), z320.other 14 (by decide), g14]),
    (by rw [r328 28, z324.other 28 (by decide), z320.other 28 (by decide), g28]),
    (by rw [r328 31, z324.other 31 (by decide), z320.other 31 (by decide), g31]),
    (by rw [r328 6, z324.other 6 (by decide), z320.other 6 (by decide), g6]),
    (by rw [r328 7, z324.other 7 (by decide), z320.other 7 (by decide), g7]),
    (by rw [r328 29, z324.other 29 (by decide), z320.other 29 (by decide), g29]),
    (by rw [r328 30, z324.other 30 (by decide), z320.other 30 (by decide), g30]),
    (by rw [r328 15, z324.other 15 (by decide), z320.other 15 (by decide), g15]),
    (by rw [r328 17, z324.other 17 (by decide), z320.other 17 (by decide), g17]),
    (by rw [r328 11, z324.other 11 (by decide), x320]),
    (by rw [r328 13, z324.other 13 (by decide), z320.other 13 (by decide), g13]),
    (by rw [r328 5, x324])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
