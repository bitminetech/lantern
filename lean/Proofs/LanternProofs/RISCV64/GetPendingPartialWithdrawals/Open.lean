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

def openLog (e : Env) (_a : Args) : List Event := [
    quiet e 148,
    quiet e 152,
    quiet e 156]


theorem runOpen (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 148 u s)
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
    (g17 : s.reg 17 = addr (idx)) :
    ∃ v t, Ready e a.mode 160 v t ∧
      Segment e u s v t (openLog e a) ∧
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
      t.reg 11 = addr (0) ∧
      t.reg 13 = addr (a.prior) ∧
      t.reg 16 = addr (a.used) := by
  let s148 := s
  have h148 : Ready e a.mode 148 u s148 := h
  have k148 : Held e s148 := keep
  have b148 : s148.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u152,s152,h152,p148,z148⟩ := writeReg h148 (by decide) (by decide) (addi 11 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode148 a.mode _ h148.board) (lantern_store_size.retireAddi _ _ h148.agree h148.board 11 0 0) rfl 11 (by decide)
    (s148.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
  have x148 : s152.reg 11 = addr (0) := by rw [z148.value,show s148.reg 0 = 0 from rfl];rfl
  have m148 := z148.mem
  have k152 := k148.put z148 (by unfold Guard;decide)
  have b152 : s152.mem = s.mem := by rw [m148]
  obtain ⟨u156,s156,h156,p152,z152⟩ := writeReg h152 (by decide) (by decide) (addi 13 12 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode152 a.mode _ h152.board) (lantern_store_size.retireAddi _ _ h152.agree h152.board 13 12 0) rfl 13 (by decide)
    (s152.reg 12 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
  have x152 : s156.reg 13 = addr (a.prior) := by rw [z152.value,z148.other 12 (by decide),g12];exact BitVec.add_zero _
  have m152 := z152.mem
  have k156 := k152.put z152 (by unfold Guard;decide)
  have b156 : s156.mem = s.mem := by rw [m152];exact b152
  obtain ⟨u160,s160,h160,p156,z156⟩ := writeReg h156 (by decide) (by decide) (addi 16 28 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode156 a.mode _ h156.board) (lantern_store_size.retireAddi _ _ h156.agree h156.board 16 28 0) rfl 16 (by decide)
    (s156.reg 28 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  have x156 : s160.reg 16 = addr (a.used) := by rw [z156.value,z152.other 28 (by decide),z148.other 28 (by decide),g28];exact BitVec.add_zero _
  have m156 := z156.mem
  have k160 := k156.put z156 (by unfold Guard;decide)
  have b160 : s160.mem = s.mem := by rw [m156];exact b156
  exact ⟨_,
    _,
    h160,
    ((p148.join p152).join p156),
    b160,
    k160,
    (by rw [z156.other 10 (by decide), z152.other 10 (by decide), z148.other 10 (by decide), g10]),
    (by rw [z156.other 12 (by decide), z152.other 12 (by decide), z148.other 12 (by decide), g12]),
    (by rw [z156.other 14 (by decide), z152.other 14 (by decide), z148.other 14 (by decide), g14]),
    (by rw [z156.other 28 (by decide), z152.other 28 (by decide), z148.other 28 (by decide), g28]),
    (by rw [z156.other 31 (by decide), z152.other 31 (by decide), z148.other 31 (by decide), g31]),
    (by rw [z156.other 6 (by decide), z152.other 6 (by decide), z148.other 6 (by decide), g6]),
    (by rw [z156.other 7 (by decide), z152.other 7 (by decide), z148.other 7 (by decide), g7]),
    (by rw [z156.other 29 (by decide), z152.other 29 (by decide), z148.other 29 (by decide), g29]),
    (by rw [z156.other 30 (by decide), z152.other 30 (by decide), z148.other 30 (by decide), g30]),
    (by rw [z156.other 15 (by decide), z152.other 15 (by decide), z148.other 15 (by decide), g15]),
    (by rw [z156.other 17 (by decide), z152.other 17 (by decide), z148.other 17 (by decide), g17]),
    (by rw [z156.other 11 (by decide), z152.other 11 (by decide), x148]),
    (by rw [z156.other 13 (by decide), x152]),
    x156⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
