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

def cycleLog (e : Env) (_a : Args) : List Event := [
    quiet e 496,
    quiet e 500]


theorem runCycle (_ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.builders)
    (h : Ready e a.preset 496 u s)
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
    ∃ v t, Ready e a.preset (if idx+1 < a.builders then 508 else 504) v t ∧
      Segment e u s v t (cycleLog e a) ∧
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
      t.reg 15 = addr (idx+1) := by
  let s496 := s
  have h496 : Ready e a.preset 496 u s496 := h
  have k496 : Held e s496 := keep
  have b496 : s496.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u500,s500,h500,p496,z496⟩ := writeReg h496 (by decide) (by decide) (addi 15 15 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode496 a.preset _ h496.board) (lantern_store_size.retireAddi _ _ h496.agree h496.board 15 15 1) rfl 15 (by decide)
    (s496.reg 15 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h496.pc,h496.sp,rfl,rfl⟩)
  have x496 : s500.reg 15 = addr (idx+1) := by rw [z496.value,g15];exact (BitVec.ofNat_add idx 1).symm
  have m496 := z496.mem
  have k500 := k496.put z496 (by unfold Guard;decide)
  have b500 : s500.mem = s.mem := by rw [m496]
  obtain ⟨u504,s504,h504,p500,m500,r500⟩ := jump500 h500 (idx+1 < a.builders) (by rw [x496,addrVal (show idx+1 < 2^64 from Nat.lt_of_le_of_lt hi he.buildersLt),z496.other 7 (by decide),g7,addrVal he.buildersLt])
  have k504 : Held e s504 := fun d hd ne => (r500 _).trans (k500 d hd ne)
  have b504 : s504.mem = s.mem := by rw [m500];exact b500
  exact ⟨_,
    _,
    h504,
    (p496.join p500),
    b504,
    k504,
    (by rw [r500 10, z496.other 10 (by decide), g10]),
    (by rw [r500 12, z496.other 12 (by decide), g12]),
    (by rw [r500 14, z496.other 14 (by decide), g14]),
    (by rw [r500 28, z496.other 28 (by decide), g28]),
    (by rw [r500 31, z496.other 31 (by decide), g31]),
    (by rw [r500 6, z496.other 6 (by decide), g6]),
    (by rw [r500 7, z496.other 7 (by decide), g7]),
    (by rw [r500 29, z496.other 29 (by decide), g29]),
    (by rw [r500 30, z496.other 30 (by decide), g30]),
    (by rw [r500 15, x496])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
