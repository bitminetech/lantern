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

def switchLog (e : Env) (a : Args) : List Event := [
    rwEvent e 196 false (a.out+32) 8,
    quiet e 200]


theorem runSwitch (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 196 u s)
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
    (g11 : s.reg 11 = addr (sum.toNat)) :
    ∃ v t, Ready e a.mode 204 v t ∧
      Segment e u s v t (switchLog e a) ∧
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
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (ws.size) := by
  let s196 := s
  have h196 : Ready e a.mode 196 u s196 := h
  have k196 : Held e s196 := keep
  have b196 : s196.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u200,s200,h200,p196,z196⟩ := load8 h196 (by decide) (by decide)
    16 (by decide) 14 32 (by generalize a.mode = pr; cases pr <;> decide) (decode196 a.mode _ h196.board) (a.out+32) (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=32) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 32).symm)
  have x196 : s200.reg 16 = addr (ws.size) :=
    z196.value.trans (congrArg addr (show readLE s196.mem (a.out+32) 8 = ws.size from by rw [b196];exact pub.count.2))
  have m196 := z196.mem
  have k200 := k196.put z196 (by unfold Guard;decide)
  have b200 : s200.mem = s.mem := by rw [m196]
  obtain ⟨u204,s204,h204,p200,z200⟩ := writeReg h200 (by decide) (by decide) (addi 13 14 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode200 a.mode _ h200.board) (lantern_store_size.retireAddi _ _ h200.agree h200.board 13 14 0) rfl 13 (by decide)
    (s200.reg 14 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  have x200 : s204.reg 13 = addr (a.out) := by rw [z200.value,z196.other 14 (by decide),g14];exact BitVec.add_zero _
  have m200 := z200.mem
  have k204 := k200.put z200 (by unfold Guard;decide)
  have b204 : s204.mem = s.mem := by rw [m200];exact b200
  exact ⟨_,
    _,
    h204,
    (p196.join p200),
    b204,
    k204,
    (by rw [z200.other 10 (by decide), z196.other 10 (by decide), g10]),
    (by rw [z200.other 12 (by decide), z196.other 12 (by decide), g12]),
    (by rw [z200.other 14 (by decide), z196.other 14 (by decide), g14]),
    (by rw [z200.other 28 (by decide), z196.other 28 (by decide), g28]),
    (by rw [z200.other 31 (by decide), z196.other 31 (by decide), g31]),
    (by rw [z200.other 6 (by decide), z196.other 6 (by decide), g6]),
    (by rw [z200.other 7 (by decide), z196.other 7 (by decide), g7]),
    (by rw [z200.other 29 (by decide), z196.other 29 (by decide), g29]),
    (by rw [z200.other 30 (by decide), z196.other 30 (by decide), g30]),
    (by rw [z200.other 15 (by decide), z196.other 15 (by decide), g15]),
    (by rw [z200.other 17 (by decide), z196.other 17 (by decide), g17]),
    (by rw [z200.other 11 (by decide), z196.other 11 (by decide), g11]),
    x200,
    (by rw [z200.other 16 (by decide), x196])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
