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

def fullLog (e : Env) (_a : Args) : List Event := [
    quiet e 124,
    quiet e 128]


theorem runFull (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (valid : a.used ≤ limit a)
    (h : Ready e a.mode 124 u s)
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
    (g5 : s.reg 5 = addr (ws.size)) :
    ∃ v t, Ready e a.mode (if limit a ≤ ws.size+a.used then 588 else 132) v t ∧
      Segment e u s v t (fullLog e a) ∧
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
  let s124 := s
  have h124 : Ready e a.mode 124 u s124 := h
  have k124 : Held e s124 := keep
  have b124 : s124.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u128,s128,h128,p124,z124⟩ := writeReg h124 (by decide) (by decide) (alu 5 5 28 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode124 a.mode _ h124.board) (lantern_store_size.retireAdd _ _ h124.agree h124.board 5 5 28) rfl 5 (by decide)
    (s124.reg 5 + s124.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
  have x124 : s128.reg 5 = addr (ws.size+a.used) := by rw [z124.value,g5,g28];exact (BitVec.ofNat_add (ws.size) (a.used)).symm
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : s128.mem = s.mem := by rw [m124]
  obtain ⟨u132,s132,h132,p128,m128,r128⟩ := jump128 h128 (limit a ≤ ws.size+a.used) (by rw [x124,addrVal (bothLt small valid),z124.other 31 (by decide),g31,addrVal (limitLt a)])
  have k132 : Held e s132 := fun d hd ne => (r128 _).trans (k128 d hd ne)
  have b132 : s132.mem = s.mem := by rw [m128];exact b128
  exact ⟨_,
    _,
    h132,
    (p124.join p128),
    b132,
    k132,
    (by rw [r128 10, z124.other 10 (by decide), g10]),
    (by rw [r128 12, z124.other 12 (by decide), g12]),
    (by rw [r128 14, z124.other 14 (by decide), g14]),
    (by rw [r128 28, z124.other 28 (by decide), g28]),
    (by rw [r128 31, z124.other 31 (by decide), g31]),
    (by rw [r128 6, z124.other 6 (by decide), g6]),
    (by rw [r128 7, z124.other 7 (by decide), g7]),
    (by rw [r128 29, z124.other 29 (by decide), g29]),
    (by rw [r128 30, z124.other 30 (by decide), g30]),
    (by rw [r128 15, z124.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
