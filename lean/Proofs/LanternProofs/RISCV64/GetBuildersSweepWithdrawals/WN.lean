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

def wnLog (e : Env) (_a : Args) : List Event := [
    quiet e 208,
    quiet e 212,
    quiet e 216]


theorem runWN (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.preset 208 u s)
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
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (dest a j))
    (g16 : s.reg 16 = addr (n+1)) :
    ∃ v t, Ready e a.preset 184 v t ∧
      Segment e u s v t (wnLog e a) ∧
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
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 13 = addr (dest a (j+1)) ∧
      t.reg 16 = addr (n) := by
  let s208 := s
  have h208 : Ready e a.preset 208 u s208 := h
  have k208 : Held e s208 := keep
  have b208 : s208.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u212,s212,h212,p208,z208⟩ := writeReg h208 (by decide) (by decide) (addi 13 13 48)
    (by generalize a.preset = pr; cases pr <;> decide) (decode208 a.preset _ h208.board) (lantern_store_size.retireAddi _ _ h208.agree h208.board 13 13 48) rfl 13 (by decide)
    (s208.reg 13 + (48 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
  have x208 : s212.reg 13 = addr (dest a (j+1)) := by rw [z208.value,g13];exact newCursor a.out j
  have m208 := z208.mem
  have k212 := k208.put z208 (by unfold Guard;decide)
  have b212 : s212.mem = s.mem := by rw [m208]
  obtain ⟨u216,s216,h216,p212,z212⟩ := writeReg h212 (by decide) (by decide) (addi 16 16 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode212 a.preset _ h212.board) (lantern_store_size.retireAddi _ _ h212.agree h212.board 16 16 4095) rfl 16 (by decide)
    (s212.reg 16 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
  have x212 : s216.reg 16 = addr (n) := by rw [z212.value,z208.other 16 (by decide),g16];rw [show addr (n+1) = addr n + addr 1 from BitVec.ofNat_add n 1,BitVec.add_assoc];exact BitVec.add_zero _
  have m212 := z212.mem
  have k216 := k212.put z212 (by unfold Guard;decide)
  have b216 : s216.mem = s.mem := by rw [m212];exact b212
  obtain ⟨u220,s220,h220,p216,m216,r216⟩ := jump216 h216
  have k220 : Held e s220 := fun d hd ne => (r216 _).trans (k216 d hd ne)
  have b220 : s220.mem = s.mem := by rw [m216];exact b216
  exact ⟨_,
    _,
    h220,
    ((p208.join p212).join p216),
    b220,
    k220,
    (by rw [r216 10, z212.other 10 (by decide), z208.other 10 (by decide), g10]),
    (by rw [r216 12, z212.other 12 (by decide), z208.other 12 (by decide), g12]),
    (by rw [r216 14, z212.other 14 (by decide), z208.other 14 (by decide), g14]),
    (by rw [r216 28, z212.other 28 (by decide), z208.other 28 (by decide), g28]),
    (by rw [r216 31, z212.other 31 (by decide), z208.other 31 (by decide), g31]),
    (by rw [r216 6, z212.other 6 (by decide), z208.other 6 (by decide), g6]),
    (by rw [r216 7, z212.other 7 (by decide), z208.other 7 (by decide), g7]),
    (by rw [r216 29, z212.other 29 (by decide), z208.other 29 (by decide), g29]),
    (by rw [r216 30, z212.other 30 (by decide), z208.other 30 (by decide), g30]),
    (by rw [r216 15, z212.other 15 (by decide), z208.other 15 (by decide), g15]),
    (by rw [r216 17, z212.other 17 (by decide), z208.other 17 (by decide), g17]),
    (by rw [r216 11, z212.other 11 (by decide), z208.other 11 (by decide), g11]),
    (by rw [r216 13, z212.other 13 (by decide), x208]),
    (by rw [r216 16, x212])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
