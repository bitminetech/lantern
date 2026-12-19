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

def cycleLog (e : Env) (_a : Args) : List Event := [
    quiet e 568]


theorem runCycle (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 568 u s)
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
    ∃ v t, Ready e a.mode 572 v t ∧
      Segment e u s v t (cycleLog e a) ∧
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
      t.reg 15 = addr (pending a (k+1)) := by
  let s568 := s
  have h568 : Ready e a.mode 568 u s568 := h
  have k568 : Held e s568 := keep
  have b568 : s568.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u572,s572,h572,p568,z568⟩ := writeReg h568 (by decide) (by decide) (addi 15 15 24)
    (by generalize a.mode = pr; cases pr <;> decide) (decode568 a.mode _ h568.board) (lantern_store_size.retireAddi _ _ h568.agree h568.board 15 15 24) rfl 15 (by decide)
    (s568.reg 15 + (24 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h568.pc,h568.sp,rfl,rfl⟩)
  have x568 : s572.reg 15 = addr (pending a (k+1)) := by rw [z568.value,g15];exact advanceQueue a k
  have m568 := z568.mem
  have k572 := k568.put z568 (by unfold Guard;decide)
  have b572 : s572.mem = s.mem := by rw [m568]
  exact ⟨_,
    _,
    h572,
    p568,
    b572,
    k572,
    (by rw [z568.other 10 (by decide), g10]),
    (by rw [z568.other 12 (by decide), g12]),
    (by rw [z568.other 14 (by decide), g14]),
    (by rw [z568.other 28 (by decide), g28]),
    (by rw [z568.other 31 (by decide), g31]),
    (by rw [z568.other 6 (by decide), g6]),
    (by rw [z568.other 7 (by decide), g7]),
    (by rw [z568.other 29 (by decide), g29]),
    (by rw [z568.other 30 (by decide), g30]),
    x568⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
