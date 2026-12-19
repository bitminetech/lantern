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

def openLog (e : Env) (_a : Args) : List Event := [
    quiet e 116,
    quiet e 120,
    quiet e 124,
    quiet e 128,
    quiet e 132,
    quiet e 136]


theorem runOpen (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.preset 116 u s)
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
    ∃ v t, Ready e a.preset 140 v t ∧
      Segment e u s v t (openLog e a) ∧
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
      t.reg 11 = addr (0) ∧
      t.reg 13 = addr (a.prior) ∧
      t.reg 16 = addr (a.used) := by
  let s116 := s
  have h116 : Ready e a.preset 116 u s116 := h
  have k116 : Held e s116 := keep
  have b116 : s116.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u120,s120,h120,p116,z116⟩ := writeReg h116 (by decide) (by decide) (addi 17 0 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode116 a.preset _ h116.board) (lantern_store_size.retireAddi _ _ h116.agree h116.board 17 0 1) rfl 17 (by decide)
    (s116.reg 0 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  have x116 : s120.reg 17 = addr (1) := by rw [z116.value,show s116.reg 0 = 0 from rfl];rfl
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : s120.mem = s.mem := by rw [m116]
  obtain ⟨u124,s124,h124,p120,z120⟩ := writeReg h120 (by decide) (by decide) (shift 17 17 40 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode120 a.preset _ h120.board) (lantern_store_size.retireSll _ _ h120.agree h120.board 17 17 40) rfl 17 (by decide)
    (s120.reg 17 <<< (40:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  have x120 : s124.reg 17 = addr (2^40) := by rw [z120.value,x116];rfl
  have m120 := z120.mem
  have k124 := k120.put z120 (by unfold Guard;decide)
  have b124 : s124.mem = s.mem := by rw [m120];exact b120
  obtain ⟨u128,s128,h128,p124,z124⟩ := writeReg h124 (by decide) (by decide) (alu 17 15 17 .OR)
    (by generalize a.preset = pr; cases pr <;> decide) (decode124 a.preset _ h124.board) (retireOr _ _ h124.agree h124.board 17 15 17) rfl 17 (by decide)
    (s124.reg 15 ||| s124.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
  have x124 : s128.reg 17 = addr ((named idx).toNat) := by rw [z124.value,z120.other 15 (by decide),z116.other 15 (by decide),g15,x120];exact flagEq idx
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : s128.mem = s.mem := by rw [m124];exact b124
  obtain ⟨u132,s132,h132,p128,z128⟩ := writeReg h128 (by decide) (by decide) (addi 11 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode128 a.preset _ h128.board) (lantern_store_size.retireAddi _ _ h128.agree h128.board 11 0 0) rfl 11 (by decide)
    (s128.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  have x128 : s132.reg 11 = addr (0) := by rw [z128.value,show s128.reg 0 = 0 from rfl];rfl
  have m128 := z128.mem
  have k132 := k128.put z128 (by unfold Guard;decide)
  have b132 : s132.mem = s.mem := by rw [m128];exact b128
  obtain ⟨u136,s136,h136,p132,z132⟩ := writeReg h132 (by decide) (by decide) (addi 13 12 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode132 a.preset _ h132.board) (lantern_store_size.retireAddi _ _ h132.agree h132.board 13 12 0) rfl 13 (by decide)
    (s132.reg 12 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  have x132 : s136.reg 13 = addr (a.prior) := by rw [z132.value,z128.other 12 (by decide),z124.other 12 (by decide),z120.other 12 (by decide),z116.other 12 (by decide),g12];exact BitVec.add_zero _
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : s136.mem = s.mem := by rw [m132];exact b132
  obtain ⟨u140,s140,h140,p136,z136⟩ := writeReg h136 (by decide) (by decide) (addi 16 28 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode136 a.preset _ h136.board) (lantern_store_size.retireAddi _ _ h136.agree h136.board 16 28 0) rfl 16 (by decide)
    (s136.reg 28 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
  have x136 : s140.reg 16 = addr (a.used) := by rw [z136.value,z132.other 28 (by decide),z128.other 28 (by decide),z124.other 28 (by decide),z120.other 28 (by decide),z116.other 28 (by decide),g28];exact BitVec.add_zero _
  have m136 := z136.mem
  have k140 := k136.put z136 (by unfold Guard;decide)
  have b140 : s140.mem = s.mem := by rw [m136];exact b136
  exact ⟨_,
    _,
    h140,
    (((((p116.join p120).join p124).join p128).join p132).join p136),
    b140,
    k140,
    (by rw [z136.other 10 (by decide), z132.other 10 (by decide), z128.other 10 (by decide), z124.other 10 (by decide), z120.other 10 (by decide), z116.other 10 (by decide), g10]),
    (by rw [z136.other 12 (by decide), z132.other 12 (by decide), z128.other 12 (by decide), z124.other 12 (by decide), z120.other 12 (by decide), z116.other 12 (by decide), g12]),
    (by rw [z136.other 14 (by decide), z132.other 14 (by decide), z128.other 14 (by decide), z124.other 14 (by decide), z120.other 14 (by decide), z116.other 14 (by decide), g14]),
    (by rw [z136.other 28 (by decide), z132.other 28 (by decide), z128.other 28 (by decide), z124.other 28 (by decide), z120.other 28 (by decide), z116.other 28 (by decide), g28]),
    (by rw [z136.other 31 (by decide), z132.other 31 (by decide), z128.other 31 (by decide), z124.other 31 (by decide), z120.other 31 (by decide), z116.other 31 (by decide), g31]),
    (by rw [z136.other 6 (by decide), z132.other 6 (by decide), z128.other 6 (by decide), z124.other 6 (by decide), z120.other 6 (by decide), z116.other 6 (by decide), g6]),
    (by rw [z136.other 7 (by decide), z132.other 7 (by decide), z128.other 7 (by decide), z124.other 7 (by decide), z120.other 7 (by decide), z116.other 7 (by decide), g7]),
    (by rw [z136.other 29 (by decide), z132.other 29 (by decide), z128.other 29 (by decide), z124.other 29 (by decide), z120.other 29 (by decide), z116.other 29 (by decide), g29]),
    (by rw [z136.other 30 (by decide), z132.other 30 (by decide), z128.other 30 (by decide), z124.other 30 (by decide), z120.other 30 (by decide), z116.other 30 (by decide), g30]),
    (by rw [z136.other 15 (by decide), z132.other 15 (by decide), z128.other 15 (by decide), z124.other 15 (by decide), z120.other 15 (by decide), z116.other 15 (by decide), g15]),
    (by rw [z136.other 17 (by decide), z132.other 17 (by decide), z128.other 17 (by decide), x124]),
    (by rw [z136.other 11 (by decide), z132.other 11 (by decide), x128]),
    (by rw [z136.other 13 (by decide), x132]),
    x136⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
