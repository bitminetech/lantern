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

def pkLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 152 false (cursor a j+32) 8,
    quiet e 156]


theorem runPK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e a.mode 152 u s)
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
    ∃ v t, Ready e a.mode (if w.validatorIndex ≠ named idx then 172 else 160) v t ∧
      Segment e u s v t (pkLog e a j) ∧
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
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 13 = addr (cursor a j) ∧
      t.reg 16 = addr (n+1) := by
  let s152 := s
  have h152 : Ready e a.mode 152 u s152 := h
  have k152 : Held e s152 := keep
  have b152 : s152.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  obtain ⟨u156,s156,h156,p152,z152⟩ := load8 h152 (by decide) (by decide)
    5 (by decide) 13 32 (by generalize a.mode = pr; cases pr <;> decide) (decode152 a.mode _ h152.board) (cursor a j+32) (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).fit (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((priorAligned he ahead.1 (off:=32) (by decide) (by decide)).rd q hq))
    (by rw [g13];exact (BitVec.ofNat_add (cursor a j) 32).symm)
  have x152 : s156.reg 5 = addr (w.validatorIndex.toNat) :=
    z152.value.trans (congrArg addr (show readLE s152.mem (cursor a j+32) 8 = w.validatorIndex.toNat from by rw [b152];exact (read.read he (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).toInput).trans ahead.2.1))
  have m152 := z152.mem
  have k156 := k152.put z152 (by unfold Guard;decide)
  have b156 : s156.mem = s.mem := by rw [m152]
  obtain ⟨u160,s160,h160,p156,m156,r156⟩ := jump156 h156 (w.validatorIndex ≠ named idx) (by rw [x152,z152.other 17 (by decide),g17];exact tags _ _)
  have k160 : Held e s160 := fun d hd ne => (r156 _).trans (k156 d hd ne)
  have b160 : s160.mem = s.mem := by rw [m156];exact b156
  exact ⟨_,
    _,
    h160,
    (p152.join p156),
    b160,
    k160,
    (by rw [r156 10, z152.other 10 (by decide), g10]),
    (by rw [r156 12, z152.other 12 (by decide), g12]),
    (by rw [r156 14, z152.other 14 (by decide), g14]),
    (by rw [r156 28, z152.other 28 (by decide), g28]),
    (by rw [r156 31, z152.other 31 (by decide), g31]),
    (by rw [r156 6, z152.other 6 (by decide), g6]),
    (by rw [r156 7, z152.other 7 (by decide), g7]),
    (by rw [r156 29, z152.other 29 (by decide), g29]),
    (by rw [r156 30, z152.other 30 (by decide), g30]),
    (by rw [r156 15, z152.other 15 (by decide), g15]),
    (by rw [r156 17, z152.other 17 (by decide), g17]),
    (by rw [r156 11, z152.other 11 (by decide), g11]),
    (by rw [r156 13, z152.other 13 (by decide), g13]),
    (by rw [r156 16, z152.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
