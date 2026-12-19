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

def wkLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 188 false (dest a j+48) 8,
    quiet e 192]


theorem runWK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e a.preset 188 u s)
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
    ∃ v t, Ready e a.preset (if w.validatorIndex ≠ named idx then 208 else 196) v t ∧
      Segment e u s v t (wkLog e a j) ∧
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
      t.reg 13 = addr (dest a j) ∧
      t.reg 16 = addr (n+1) := by
  let s188 := s
  have h188 : Ready e a.preset 188 u s188 := h
  have k188 : Held e s188 := keep
  have b188 : s188.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  obtain ⟨u192,s192,h192,p188,z188⟩ := load8 h188 (by decide) (by decide)
    5 (by decide) 13 48 (by generalize a.preset = pr; cases pr <;> decide) (decode188 a.preset _ h188.board) (dest a j+48) (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).fit ((destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).wr q hq)).1)
    (by rw [g13];exact (BitVec.ofNat_add (dest a j) 48).symm)
  have x188 : s192.reg 5 = addr (w.validatorIndex.toNat) :=
    z188.value.trans (congrArg addr (show readLE s188.mem (dest a j+48) 8 = w.validatorIndex.toNat from by rw [b188];exact ahead.2.1))
  have m188 := z188.mem
  have k192 := k188.put z188 (by unfold Guard;decide)
  have b192 : s192.mem = s.mem := by rw [m188]
  obtain ⟨u196,s196,h196,p192,m192,r192⟩ := jump192 h192 (w.validatorIndex ≠ named idx) (by rw [x188,z188.other 17 (by decide),g17];exact tags _ _)
  have k196 : Held e s196 := fun d hd ne => (r192 _).trans (k192 d hd ne)
  have b196 : s196.mem = s.mem := by rw [m192];exact b192
  exact ⟨_,
    _,
    h196,
    (p188.join p192),
    b196,
    k196,
    (by rw [r192 10, z188.other 10 (by decide), g10]),
    (by rw [r192 12, z188.other 12 (by decide), g12]),
    (by rw [r192 14, z188.other 14 (by decide), g14]),
    (by rw [r192 28, z188.other 28 (by decide), g28]),
    (by rw [r192 31, z188.other 31 (by decide), g31]),
    (by rw [r192 6, z188.other 6 (by decide), g6]),
    (by rw [r192 7, z188.other 7 (by decide), g7]),
    (by rw [r192 29, z188.other 29 (by decide), g29]),
    (by rw [r192 30, z188.other 30 (by decide), g30]),
    (by rw [r192 15, z188.other 15 (by decide), g15]),
    (by rw [r192 17, z188.other 17 (by decide), g17]),
    (by rw [r192 11, z188.other 11 (by decide), g11]),
    (by rw [r192 13, z188.other 13 (by decide), g13]),
    (by rw [r192 16, z188.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
