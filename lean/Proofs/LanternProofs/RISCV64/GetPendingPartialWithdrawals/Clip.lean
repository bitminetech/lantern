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

def clipLog (e : Env) (_a : Args) : List Event := [
    quiet e 332]


theorem runClip (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a.mode 332 u s)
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
    (_g11 : s.reg 11 = addr (amount.toNat))
    (g13 : s.reg 13 = addr (source a idx))
    (g5 : s.reg 5 = addr (requested m a k)) :
    ∃ v t, Ready e a.mode 336 v t ∧
      Segment e u s v t (clipLog e a) ∧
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
      t.reg 11 = addr (requested m a k) ∧
      t.reg 13 = addr (source a idx) := by
  let s332 := s
  have h332 : Ready e a.mode 332 u s332 := h
  have k332 : Held e s332 := keep
  have b332 : s332.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u336,s336,h336,p332,z332⟩ := writeReg h332 (by decide) (by decide) (addi 11 5 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode332 a.mode _ h332.board) (lantern_store_size.retireAddi _ _ h332.agree h332.board 11 5 0) rfl 11 (by decide)
    (s332.reg 5 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h332.pc,h332.sp,rfl,rfl⟩)
  have x332 : s336.reg 11 = addr (requested m a k) := by rw [z332.value,g5];exact BitVec.add_zero _
  have m332 := z332.mem
  have k336 := k332.put z332 (by unfold Guard;decide)
  have b336 : s336.mem = s.mem := by rw [m332]
  exact ⟨_,
    _,
    h336,
    p332,
    b336,
    k336,
    (by rw [z332.other 10 (by decide), g10]),
    (by rw [z332.other 12 (by decide), g12]),
    (by rw [z332.other 14 (by decide), g14]),
    (by rw [z332.other 28 (by decide), g28]),
    (by rw [z332.other 31 (by decide), g31]),
    (by rw [z332.other 6 (by decide), g6]),
    (by rw [z332.other 7 (by decide), g7]),
    (by rw [z332.other 29 (by decide), g29]),
    (by rw [z332.other 30 (by decide), g30]),
    (by rw [z332.other 15 (by decide), g15]),
    (by rw [z332.other 17 (by decide), g17]),
    x332,
    (by rw [z332.other 13 (by decide), g13])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
