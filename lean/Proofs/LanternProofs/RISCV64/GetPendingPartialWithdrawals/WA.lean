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

def waLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 216 false (dest a j+80) 8,
    quiet e 220,
    quiet e 224]


theorem runWA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e a.mode 216 u s)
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
    ∃ v t, Ready e a.mode (if 2^64 ≤ sum.toNat+w.amount.toNat then 620 else 228) v t ∧
      Segment e u s v t (waLog e a j) ∧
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
      t.reg 11 = addr (sum.toNat+w.amount.toNat) ∧
      t.reg 13 = addr (dest a j) ∧
      t.reg 16 = addr (n+1) := by
  let s216 := s
  have h216 : Ready e a.mode 216 u s216 := h
  have k216 : Held e s216 := keep
  have b216 : s216.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  obtain ⟨u220,s220,h220,p216,z216⟩ := load8 h216 (by decide) (by decide)
    5 (by decide) 13 80 (by generalize a.mode = pr; cases pr <;> decide) (decode216 a.mode _ h216.board) (dest a j+80) (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)).fit ((destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)).aligned rfl)
    (fun q hrd => by rw [← ha.1.read]; exact (ha.2.writePerm q ((destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)).wr q hrd)).1)
    (by rw [g13];exact (BitVec.ofNat_add (dest a j) 80).symm)
  have x216 : s220.reg 5 = addr (w.amount.toNat) :=
    z216.value.trans (congrArg addr (show readLE s216.mem (dest a j+80) 8 = w.amount.toNat from by rw [b216];exact ahead.2.2))
  have m216 := z216.mem
  have k220 := k216.put z216 (by unfold Guard;decide)
  have b220 : s220.mem = s.mem := by rw [m216]
  obtain ⟨u224,s224,h224,p220,z220⟩ := writeReg h220 (by decide) (by decide) (alu 11 11 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode220 a.mode _ h220.board) (lantern_store_size.retireAdd _ _ h220.agree h220.board 11 11 5) rfl 11 (by decide)
    (s220.reg 11 + s220.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
  have x220 : s224.reg 11 = addr (sum.toNat+w.amount.toNat) := by rw [z220.value,z216.other 11 (by decide),g11,x216];exact (BitVec.ofNat_add (sum.toNat) (w.amount.toNat)).symm
  have m220 := z220.mem
  have k224 := k220.put z220 (by unfold Guard;decide)
  have b224 : s224.mem = s.mem := by rw [m220];exact b220
  obtain ⟨u228,s228,h228,p224,m224,r224⟩ := jump224 h224 (2^64 ≤ sum.toNat+w.amount.toNat) (by rw [x220,z220.other 5 (by decide),x216];exact carry _ _)
  have k228 : Held e s228 := fun d hd ne => (r224 _).trans (k224 d hd ne)
  have b228 : s228.mem = s.mem := by rw [m224];exact b224
  exact ⟨_,
    _,
    h228,
    ((p216.join p220).join p224),
    b228,
    k228,
    (by rw [r224 10, z220.other 10 (by decide), z216.other 10 (by decide), g10]),
    (by rw [r224 12, z220.other 12 (by decide), z216.other 12 (by decide), g12]),
    (by rw [r224 14, z220.other 14 (by decide), z216.other 14 (by decide), g14]),
    (by rw [r224 28, z220.other 28 (by decide), z216.other 28 (by decide), g28]),
    (by rw [r224 31, z220.other 31 (by decide), z216.other 31 (by decide), g31]),
    (by rw [r224 6, z220.other 6 (by decide), z216.other 6 (by decide), g6]),
    (by rw [r224 7, z220.other 7 (by decide), z216.other 7 (by decide), g7]),
    (by rw [r224 29, z220.other 29 (by decide), z216.other 29 (by decide), g29]),
    (by rw [r224 30, z220.other 30 (by decide), z216.other 30 (by decide), g30]),
    (by rw [r224 15, z220.other 15 (by decide), z216.other 15 (by decide), g15]),
    (by rw [r224 17, z220.other 17 (by decide), z216.other 17 (by decide), g17]),
    (by rw [r224 11, x220]),
    (by rw [r224 13, z220.other 13 (by decide), z216.other 13 (by decide), g13]),
    (by rw [r224 16, z220.other 16 (by decide), z216.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
