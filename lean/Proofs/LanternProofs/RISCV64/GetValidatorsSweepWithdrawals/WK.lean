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

def wkLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 196 false (dest a j+48) 8,
    quiet e 200]


theorem runWK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e a.mode 196 u s)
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
    (g13 : s.reg 13 = addr (dest a j))
    (g16 : s.reg 16 = addr (n+1)) :
    ∃ v t, Ready e a.mode (if w.validatorIndex ≠ named idx then 216 else 204) v t ∧
      Segment e u s v t (wkLog e a j) ∧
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
      t.reg 13 = addr (dest a j) ∧
      t.reg 16 = addr (n+1) := by
  let s196 := s
  have h196 : Ready e a.mode 196 u s196 := h
  have k196 : Held e s196 := keep
  have b196 : s196.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  obtain ⟨u200,s200,h200,p196,z196⟩ := load8 h196 (by decide) (by decide)
    5 (by decide) 13 48 (by generalize a.mode = pr; cases pr <;> decide) (decode196 a.mode _ h196.board) (dest a j+48) (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).fit ((destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).wr q hq)).1)
    (by rw [g13];exact (BitVec.ofNat_add (dest a j) 48).symm)
  have x196 : s200.reg 5 = addr (w.validatorIndex.toNat) :=
    z196.value.trans (congrArg addr (show readLE s196.mem (dest a j+48) 8 = w.validatorIndex.toNat from by rw [b196];exact ahead.2.1))
  have m196 := z196.mem
  have k200 := k196.put z196 (by unfold Guard;decide)
  have b200 : s200.mem = s.mem := by rw [m196]
  obtain ⟨u204,s204,h204,p200,m200,r200⟩ := jump200 h200 (w.validatorIndex ≠ named idx) (by rw [x196,z196.other 17 (by decide),g17];exact tags _ _)
  have k204 : Held e s204 := fun d hd ne => (r200 _).trans (k200 d hd ne)
  have b204 : s204.mem = s.mem := by rw [m200];exact b200
  exact ⟨_,
    _,
    h204,
    (p196.join p200),
    b204,
    k204,
    (by rw [r200 10, z196.other 10 (by decide), g10]),
    (by rw [r200 12, z196.other 12 (by decide), g12]),
    (by rw [r200 14, z196.other 14 (by decide), g14]),
    (by rw [r200 28, z196.other 28 (by decide), g28]),
    (by rw [r200 31, z196.other 31 (by decide), g31]),
    (by rw [r200 6, z196.other 6 (by decide), g6]),
    (by rw [r200 7, z196.other 7 (by decide), g7]),
    (by rw [r200 29, z196.other 29 (by decide), g29]),
    (by rw [r200 30, z196.other 30 (by decide), g30]),
    (by rw [r200 15, z196.other 15 (by decide), g15]),
    (by rw [r200 17, z196.other 17 (by decide), g17]),
    (by rw [r200 11, z196.other 11 (by decide), g11]),
    (by rw [r200 13, z196.other 13 (by decide), g13]),
    (by rw [r200 16, z196.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
