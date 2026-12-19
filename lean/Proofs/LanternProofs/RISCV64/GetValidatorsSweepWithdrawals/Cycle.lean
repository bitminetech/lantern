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

def cycleLog (e : Env) (_a : Args) : List Event := [
    quiet e 584,
    quiet e 588]


theorem runCycle (_ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.validators)
    (h : Ready e a.mode 584 u s)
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
    ∃ v t, Ready e a.mode (if idx+1 < a.validators then 596 else 592) v t ∧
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
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx+1) := by
  let s584 := s
  have h584 : Ready e a.mode 584 u s584 := h
  have k584 : Held e s584 := keep
  have b584 : s584.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u588,s588,h588,p584,z584⟩ := writeReg h584 (by decide) (by decide) (addi 15 15 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode584 a.mode _ h584.board) (lantern_store_size.retireAddi _ _ h584.agree h584.board 15 15 1) rfl 15 (by decide)
    (s584.reg 15 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h584.pc,h584.sp,rfl,rfl⟩)
  have x584 : s588.reg 15 = addr (idx+1) := by rw [z584.value,g15];exact (BitVec.ofNat_add idx 1).symm
  have m584 := z584.mem
  have k588 := k584.put z584 (by unfold Guard;decide)
  have b588 : s588.mem = s.mem := by rw [m584]
  obtain ⟨u592,s592,h592,p588,m588,r588⟩ := jump588 h588 (idx+1 < a.validators) (by rw [x584,addrVal (show idx+1 < 2^64 from Nat.lt_of_le_of_lt hi he.validatorsLt),z584.other 7 (by decide),g7,addrVal he.validatorsLt])
  have k592 : Held e s592 := fun d hd ne => (r588 _).trans (k588 d hd ne)
  have b592 : s592.mem = s.mem := by rw [m588];exact b588
  exact ⟨_,
    _,
    h592,
    (p584.join p588),
    b592,
    k592,
    (by rw [r588 10, z584.other 10 (by decide), g10]),
    (by rw [r588 12, z584.other 12 (by decide), g12]),
    (by rw [r588 14, z584.other 14 (by decide), g14]),
    (by rw [r588 28, z584.other 28 (by decide), g28]),
    (by rw [r588 31, z584.other 31 (by decide), g31]),
    (by rw [r588 6, z584.other 6 (by decide), g6]),
    (by rw [r588 7, z584.other 7 (by decide), g7]),
    (by rw [r588 29, z584.other 29 (by decide), g29]),
    (by rw [r588 30, z584.other 30 (by decide), g30]),
    (by rw [r588 15, x584])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
