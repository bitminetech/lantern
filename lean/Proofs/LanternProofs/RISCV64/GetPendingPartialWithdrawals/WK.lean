import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetPendingPartialWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def wkLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 208 false (dest a j+48) 8,
    quiet e 212]


theorem runWK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e a.mode 208 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (a.queued))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (pending a k))
    (g17 : s.reg 17 = addr (idx))
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (dest a j))
    (g16 : s.reg 16 = addr (n+1)) :
    ∃ v t, Ready e a.mode (if w.validatorIndex ≠ named idx then 228 else 216) v t ∧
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
      t.reg 29 = addr (a.queued) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (pending a k) ∧
      t.reg 17 = addr (idx) ∧
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 13 = addr (dest a j) ∧
      t.reg 16 = addr (n+1) := by
  let s208 := s
  have h208 : Ready e a.mode 208 u s208 := h
  have k208 : Held e s208 := keep
  have b208 : s208.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  obtain ⟨u212,s212,h212,p208,z208⟩ := load8 h208 (by decide) (by decide)
    5 (by decide) 13 48 (by generalize a.mode = pr; cases pr <;> decide) (decode208 a.mode _ h208.board) (dest a j+48) (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).fit ((destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).aligned rfl)
    (fun q hrd => by rw [← ha.1.read]; exact (ha.2.writePerm q ((destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).wr q hrd)).1)
    (by rw [g13];exact (BitVec.ofNat_add (dest a j) 48).symm)
  have x208 : s212.reg 5 = addr (w.validatorIndex.toNat) :=
    z208.value.trans (congrArg addr (show readLE s208.mem (dest a j+48) 8 = w.validatorIndex.toNat from by rw [b208];exact ahead.2.1))
  have m208 := z208.mem
  have k212 := k208.put z208 (by unfold Guard;decide)
  have b212 : s212.mem = s.mem := by rw [m208]
  obtain ⟨u216,s216,h216,p212,m212,r212⟩ := jump212 h212 (w.validatorIndex ≠ named idx) (by rw [x208,z208.other 17 (by decide),g17];exact tagIndex _ _)
  have k216 : Held e s216 := fun d hd ne => (r212 _).trans (k212 d hd ne)
  have b216 : s216.mem = s.mem := by rw [m212];exact b212
  exact ⟨_,
    _,
    h216,
    (p208.join p212),
    b216,
    k216,
    (by rw [r212 10, z208.other 10 (by decide), g10]),
    (by rw [r212 12, z208.other 12 (by decide), g12]),
    (by rw [r212 14, z208.other 14 (by decide), g14]),
    (by rw [r212 28, z208.other 28 (by decide), g28]),
    (by rw [r212 31, z208.other 31 (by decide), g31]),
    (by rw [r212 6, z208.other 6 (by decide), g6]),
    (by rw [r212 7, z208.other 7 (by decide), g7]),
    (by rw [r212 29, z208.other 29 (by decide), g29]),
    (by rw [r212 30, z208.other 30 (by decide), g30]),
    (by rw [r212 15, z208.other 15 (by decide), g15]),
    (by rw [r212 17, z208.other 17 (by decide), g17]),
    (by rw [r212 11, z208.other 11 (by decide), g11]),
    (by rw [r212 13, z208.other 13 (by decide), g13]),
    (by rw [r212 16, z208.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
