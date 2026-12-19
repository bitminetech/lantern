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

def paLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 152 false (cursor a j+64) 8,
    quiet e 156,
    quiet e 160]


theorem runPA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e a.preset 152 u s)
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
    (g13 : s.reg 13 = addr (cursor a j))
    (g16 : s.reg 16 = addr (n+1)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ sum.toNat+w.amount.toNat then 556 else 164) v t ∧
      Segment e u s v t (paLog e a j) ∧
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
      t.reg 11 = addr (sum.toNat+w.amount.toNat) ∧
      t.reg 13 = addr (cursor a j) ∧
      t.reg 16 = addr (n+1) := by
  let s152 := s
  have h152 : Ready e a.preset 152 u s152 := h
  have k152 : Held e s152 := keep
  have b152 : s152.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  obtain ⟨u156,s156,h156,p152,z152⟩ := load8 h152 (by decide) (by decide)
    5 (by decide) 13 64 (by generalize a.preset = pr; cases pr <;> decide) (decode152 a.preset _ h152.board) (cursor a j+64) (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).fit (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((priorAligned he ahead.1 (off:=64) (by decide) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (cursor a j) 64).symm)
  have x152 : s156.reg 5 = addr (w.amount.toNat) :=
    z152.value.trans (congrArg addr (show readLE s152.mem (cursor a j+64) 8 = w.amount.toNat from by rw [b152];exact (read.read he (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).toInput).trans ahead.2.2))
  have m152 := z152.mem
  have k156 := k152.put z152 (by unfold Guard;decide)
  have b156 : s156.mem = s.mem := by rw [m152]
  obtain ⟨u160,s160,h160,p156,z156⟩ := writeReg h156 (by decide) (by decide) (alu 11 11 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode156 a.preset _ h156.board) (lantern_store_size.retireAdd _ _ h156.agree h156.board 11 11 5) rfl 11 (by decide)
    (s156.reg 11 + s156.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  have x156 : s160.reg 11 = addr (sum.toNat+w.amount.toNat) := by rw [z156.value,z152.other 11 (by decide),g11,x152];exact (BitVec.ofNat_add (sum.toNat) (w.amount.toNat)).symm
  have m156 := z156.mem
  have k160 := k156.put z156 (by unfold Guard;decide)
  have b160 : s160.mem = s.mem := by rw [m156];exact b156
  obtain ⟨u164,s164,h164,p160,m160,r160⟩ := jump160 h160 (2^64 ≤ sum.toNat+w.amount.toNat) (by rw [x156,z156.other 5 (by decide),x152];exact carry _ _)
  have k164 : Held e s164 := fun d hd ne => (r160 _).trans (k160 d hd ne)
  have b164 : s164.mem = s.mem := by rw [m160];exact b160
  exact ⟨_,
    _,
    h164,
    ((p152.join p156).join p160),
    b164,
    k164,
    (by rw [r160 10, z156.other 10 (by decide), z152.other 10 (by decide), g10]),
    (by rw [r160 12, z156.other 12 (by decide), z152.other 12 (by decide), g12]),
    (by rw [r160 14, z156.other 14 (by decide), z152.other 14 (by decide), g14]),
    (by rw [r160 28, z156.other 28 (by decide), z152.other 28 (by decide), g28]),
    (by rw [r160 31, z156.other 31 (by decide), z152.other 31 (by decide), g31]),
    (by rw [r160 6, z156.other 6 (by decide), z152.other 6 (by decide), g6]),
    (by rw [r160 7, z156.other 7 (by decide), z152.other 7 (by decide), g7]),
    (by rw [r160 29, z156.other 29 (by decide), z152.other 29 (by decide), g29]),
    (by rw [r160 30, z156.other 30 (by decide), z152.other 30 (by decide), g30]),
    (by rw [r160 15, z156.other 15 (by decide), z152.other 15 (by decide), g15]),
    (by rw [r160 17, z156.other 17 (by decide), z152.other 17 (by decide), g17]),
    (by rw [r160 11, x156]),
    (by rw [r160 13, z156.other 13 (by decide), z152.other 13 (by decide), g13]),
    (by rw [r160 16, z156.other 16 (by decide), z152.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
