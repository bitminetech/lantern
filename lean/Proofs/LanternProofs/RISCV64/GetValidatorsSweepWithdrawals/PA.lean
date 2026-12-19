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

def paLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 160 false (cursor a j+64) 8,
    quiet e 164,
    quiet e 168]


theorem runPA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e a.mode 160 u s)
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
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (cursor a j))
    (g16 : s.reg 16 = addr (n+1)) :
    ∃ v t, Ready e a.mode (if 2^64 ≤ sum.toNat+w.amount.toNat then 644 else 172) v t ∧
      Segment e u s v t (paLog e a j) ∧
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
      t.reg 11 = addr (sum.toNat+w.amount.toNat) ∧
      t.reg 13 = addr (cursor a j) ∧
      t.reg 16 = addr (n+1) := by
  let s160 := s
  have h160 : Ready e a.mode 160 u s160 := h
  have k160 : Held e s160 := keep
  have b160 : s160.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  obtain ⟨u164,s164,h164,p160,z160⟩ := load8 h160 (by decide) (by decide)
    5 (by decide) 13 64 (by generalize a.mode = pr; cases pr <;> decide) (decode160 a.mode _ h160.board) (cursor a j+64) (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).fit (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((priorAligned he ahead.1 (off:=64) (by decide) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (cursor a j) 64).symm)
  have x160 : s164.reg 5 = addr (w.amount.toNat) :=
    z160.value.trans (congrArg addr (show readLE s160.mem (cursor a j+64) 8 = w.amount.toNat from by rw [b160];exact (read.read he (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).toInput).trans ahead.2.2))
  have m160 := z160.mem
  have k164 := k160.put z160 (by unfold Guard;decide)
  have b164 : s164.mem = s.mem := by rw [m160]
  obtain ⟨u168,s168,h168,p164,z164⟩ := writeReg h164 (by decide) (by decide) (alu 11 11 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode164 a.mode _ h164.board) (lantern_store_size.retireAdd _ _ h164.agree h164.board 11 11 5) rfl 11 (by decide)
    (s164.reg 11 + s164.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  have x164 : s168.reg 11 = addr (sum.toNat+w.amount.toNat) := by rw [z164.value,z160.other 11 (by decide),g11,x160];exact (BitVec.ofNat_add (sum.toNat) (w.amount.toNat)).symm
  have m164 := z164.mem
  have k168 := k164.put z164 (by unfold Guard;decide)
  have b168 : s168.mem = s.mem := by rw [m164];exact b164
  obtain ⟨u172,s172,h172,p168,m168,r168⟩ := jump168 h168 (2^64 ≤ sum.toNat+w.amount.toNat) (by rw [x164,z164.other 5 (by decide),x160];exact carry _ _)
  have k172 : Held e s172 := fun d hd ne => (r168 _).trans (k168 d hd ne)
  have b172 : s172.mem = s.mem := by rw [m168];exact b168
  exact ⟨_,
    _,
    h172,
    ((p160.join p164).join p168),
    b172,
    k172,
    (by rw [r168 10, z164.other 10 (by decide), z160.other 10 (by decide), g10]),
    (by rw [r168 12, z164.other 12 (by decide), z160.other 12 (by decide), g12]),
    (by rw [r168 14, z164.other 14 (by decide), z160.other 14 (by decide), g14]),
    (by rw [r168 28, z164.other 28 (by decide), z160.other 28 (by decide), g28]),
    (by rw [r168 31, z164.other 31 (by decide), z160.other 31 (by decide), g31]),
    (by rw [r168 6, z164.other 6 (by decide), z160.other 6 (by decide), g6]),
    (by rw [r168 7, z164.other 7 (by decide), z160.other 7 (by decide), g7]),
    (by rw [r168 29, z164.other 29 (by decide), z160.other 29 (by decide), g29]),
    (by rw [r168 30, z164.other 30 (by decide), z160.other 30 (by decide), g30]),
    (by rw [r168 15, z164.other 15 (by decide), z160.other 15 (by decide), g15]),
    (by rw [r168 17, z164.other 17 (by decide), z160.other 17 (by decide), g17]),
    (by rw [r168 11, x164]),
    (by rw [r168 13, z164.other 13 (by decide), z160.other 13 (by decide), g13]),
    (by rw [r168 16, z164.other 16 (by decide), z160.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
