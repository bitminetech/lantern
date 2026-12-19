import LanternProofs.ValidatorSweepMatching
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def openLog (e : Env) (_a : Args) : List Event := [
    quiet e 132,
    quiet e 136,
    quiet e 140,
    quiet e 144]


theorem runOpen (_ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.validators)
    (h : Ready e a.mode 132 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (idx)) :
    ∃ v t, Ready e a.mode 148 v t ∧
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
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx) ∧
      t.reg 17 = addr ((named idx).toNat) ∧
      t.reg 11 = addr (0) ∧
      t.reg 13 = addr (a.prior) ∧
      t.reg 16 = addr (a.used) := by
  let s132 := s
  have h132 : Ready e a.mode 132 u s132 := h
  have k132 : Held e s132 := keep
  have b132 : s132.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u136,s136,h136,p132,z132⟩ := writeReg h132 (by decide) (by decide) (addi 17 15 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode132 a.mode _ h132.board) (lantern_store_size.retireAddi _ _ h132.agree h132.board 17 15 0) rfl 17 (by decide)
    (s132.reg 15 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  have x132 : s136.reg 17 = addr ((named idx).toNat) := by rw [z132.value,g15];rw [← idEq idx (Nat.lt_trans hi he.validatorsLt)];exact BitVec.add_zero _
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : s136.mem = s.mem := by rw [m132]
  obtain ⟨u140,s140,h140,p136,z136⟩ := writeReg h136 (by decide) (by decide) (addi 11 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode136 a.mode _ h136.board) (lantern_store_size.retireAddi _ _ h136.agree h136.board 11 0 0) rfl 11 (by decide)
    (s136.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
  have x136 : s140.reg 11 = addr (0) := by rw [z136.value,show s136.reg 0 = 0 from rfl];rfl
  have m136 := z136.mem
  have k140 := k136.put z136 (by unfold Guard;decide)
  have b140 : s140.mem = s.mem := by rw [m136];exact b136
  obtain ⟨u144,s144,h144,p140,z140⟩ := writeReg h140 (by decide) (by decide) (addi 13 12 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode140 a.mode _ h140.board) (lantern_store_size.retireAddi _ _ h140.agree h140.board 13 12 0) rfl 13 (by decide)
    (s140.reg 12 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  have x140 : s144.reg 13 = addr (a.prior) := by rw [z140.value,z136.other 12 (by decide),z132.other 12 (by decide),g12];exact BitVec.add_zero _
  have m140 := z140.mem
  have k144 := k140.put z140 (by unfold Guard;decide)
  have b144 : s144.mem = s.mem := by rw [m140];exact b140
  obtain ⟨u148,s148,h148,p144,z144⟩ := writeReg h144 (by decide) (by decide) (addi 16 28 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode144 a.mode _ h144.board) (lantern_store_size.retireAddi _ _ h144.agree h144.board 16 28 0) rfl 16 (by decide)
    (s144.reg 28 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
  have x144 : s148.reg 16 = addr (a.used) := by rw [z144.value,z140.other 28 (by decide),z136.other 28 (by decide),z132.other 28 (by decide),g28];exact BitVec.add_zero _
  have m144 := z144.mem
  have k148 := k144.put z144 (by unfold Guard;decide)
  have b148 : s148.mem = s.mem := by rw [m144];exact b144
  exact ⟨_,
    _,
    h148,
    (((p132.join p136).join p140).join p144),
    b148,
    k148,
    (by rw [z144.other 10 (by decide), z140.other 10 (by decide), z136.other 10 (by decide), z132.other 10 (by decide), g10]),
    (by rw [z144.other 12 (by decide), z140.other 12 (by decide), z136.other 12 (by decide), z132.other 12 (by decide), g12]),
    (by rw [z144.other 14 (by decide), z140.other 14 (by decide), z136.other 14 (by decide), z132.other 14 (by decide), g14]),
    (by rw [z144.other 28 (by decide), z140.other 28 (by decide), z136.other 28 (by decide), z132.other 28 (by decide), g28]),
    (by rw [z144.other 31 (by decide), z140.other 31 (by decide), z136.other 31 (by decide), z132.other 31 (by decide), g31]),
    (by rw [z144.other 6 (by decide), z140.other 6 (by decide), z136.other 6 (by decide), z132.other 6 (by decide), g6]),
    (by rw [z144.other 7 (by decide), z140.other 7 (by decide), z136.other 7 (by decide), z132.other 7 (by decide), g7]),
    (by rw [z144.other 29 (by decide), z140.other 29 (by decide), z136.other 29 (by decide), z132.other 29 (by decide), g29]),
    (by rw [z144.other 30 (by decide), z140.other 30 (by decide), z136.other 30 (by decide), z132.other 30 (by decide), g30]),
    (by rw [z144.other 15 (by decide), z140.other 15 (by decide), z136.other 15 (by decide), z132.other 15 (by decide), g15]),
    (by rw [z144.other 17 (by decide), z140.other 17 (by decide), z136.other 17 (by decide), x132]),
    (by rw [z144.other 11 (by decide), z140.other 11 (by decide), x136]),
    (by rw [z144.other 13 (by decide), x140]),
    x144⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
