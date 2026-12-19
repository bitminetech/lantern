import LanternProofs.ValidatorSweepAmounts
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

def otherLog (e : Env) (_a : Args) : List Event := [
    quiet e 284,
    quiet e 288]


theorem runOther (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a.mode 284 u s)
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
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (amount.toNat))
    (g13 : s.reg 13 = addr (source a idx))
    (g5 : s.reg 5 = addr (prefixByte m a idx)) :
    ∃ v t, Ready e a.mode (if prefixByte m a idx ≠ lastPrefix a.era then 584 else 292) v t ∧
      Segment e u s v t (otherLog e a) ∧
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
      t.reg 11 = addr (amount.toNat) ∧
      t.reg 13 = addr (source a idx) := by
  let s284 := s
  have h284 : Ready e a.mode 284 u s284 := h
  have k284 : Held e s284 := keep
  have b284 : s284.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u288,s288,h288,p284,z284⟩ := writeReg h284 (by decide) (by decide) (addi 16 0 (match a.mode with | .legacy => 1 | .modern => 2 | .gloas => 2 | .legacyMin => 1 | .modernMin => 2 | .gloasMin => 2))
    (by generalize a.mode = pr; cases pr <;> decide) (decode284 a.mode _ h284.board) (lantern_store_size.retireAddi _ _ h284.agree h284.board 16 0 (match a.mode with | .legacy => 1 | .modern => 2 | .gloas => 2 | .legacyMin => 1 | .modernMin => 2 | .gloasMin => 2)) rfl 16 (by decide)
    (s284.reg 0 + ((match a.mode with | .legacy => 1 | .modern => 2 | .gloas => 2 | .legacyMin => 1 | .modernMin => 2 | .gloasMin => 2) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h284.pc,h284.sp,rfl,rfl⟩)
  have x284 : s288.reg 16 = addr (lastPrefix a.era) := by rw [z284.value,show s284.reg 0 = 0 from rfl];unfold Args.mode;cases a.preset <;> cases a.era <;> rfl
  have m284 := z284.mem
  have k288 := k284.put z284 (by unfold Guard;decide)
  have b288 : s288.mem = s.mem := by rw [m284]
  obtain ⟨u292,s292,h292,p288,m288,r288⟩ := jump288 h288 (prefixByte m a idx ≠ lastPrefix a.era) (by rw [z284.other 5 (by decide),g5,x284];exact not_congr (sameAddr (prefixLt _ _ _) (lastLt a)))
  have k292 : Held e s292 := fun d hd ne => (r288 _).trans (k288 d hd ne)
  have b292 : s292.mem = s.mem := by rw [m288];exact b288
  exact ⟨_,
    _,
    h292,
    (p284.join p288),
    b292,
    k292,
    (by rw [r288 10, z284.other 10 (by decide), g10]),
    (by rw [r288 12, z284.other 12 (by decide), g12]),
    (by rw [r288 14, z284.other 14 (by decide), g14]),
    (by rw [r288 28, z284.other 28 (by decide), g28]),
    (by rw [r288 31, z284.other 31 (by decide), g31]),
    (by rw [r288 6, z284.other 6 (by decide), g6]),
    (by rw [r288 7, z284.other 7 (by decide), g7]),
    (by rw [r288 29, z284.other 29 (by decide), g29]),
    (by rw [r288 30, z284.other 30 (by decide), g30]),
    (by rw [r288 15, z284.other 15 (by decide), g15]),
    (by rw [r288 17, z284.other 17 (by decide), g17]),
    (by rw [r288 11, z284.other 11 (by decide), g11]),
    (by rw [r288 13, z284.other 13 (by decide), g13])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
