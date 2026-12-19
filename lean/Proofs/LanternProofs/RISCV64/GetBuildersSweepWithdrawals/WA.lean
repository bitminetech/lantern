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

def waLog (e : Env) (a : Args) (j : Nat) : List Event := [
    rwEvent e 196 false (dest a j+80) 8,
    quiet e 200,
    quiet e 204]


theorem runWA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e a.preset 196 u s)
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
    ∃ v t, Ready e a.preset (if 2^64 ≤ sum.toNat+w.amount.toNat then 556 else 208) v t ∧
      Segment e u s v t (waLog e a j) ∧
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
      t.reg 13 = addr (dest a j) ∧
      t.reg 16 = addr (n+1) := by
  let s196 := s
  have h196 : Ready e a.preset 196 u s196 := h
  have k196 : Held e s196 := keep
  have b196 : s196.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  obtain ⟨u200,s200,h200,p196,z196⟩ := load8 h196 (by decide) (by decide)
    5 (by decide) 13 80 (by generalize a.preset = pr; cases pr <;> decide) (decode196 a.preset _ h196.board) (dest a j+80) (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)).fit ((destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)).wr q hq)).1)
    (by rw [g13];exact (BitVec.ofNat_add (dest a j) 80).symm)
  have x196 : s200.reg 5 = addr (w.amount.toNat) :=
    z196.value.trans (congrArg addr (show readLE s196.mem (dest a j+80) 8 = w.amount.toNat from by rw [b196];exact ahead.2.2))
  have m196 := z196.mem
  have k200 := k196.put z196 (by unfold Guard;decide)
  have b200 : s200.mem = s.mem := by rw [m196]
  obtain ⟨u204,s204,h204,p200,z200⟩ := writeReg h200 (by decide) (by decide) (alu 11 11 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode200 a.preset _ h200.board) (lantern_store_size.retireAdd _ _ h200.agree h200.board 11 11 5) rfl 11 (by decide)
    (s200.reg 11 + s200.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  have x200 : s204.reg 11 = addr (sum.toNat+w.amount.toNat) := by rw [z200.value,z196.other 11 (by decide),g11,x196];exact (BitVec.ofNat_add (sum.toNat) (w.amount.toNat)).symm
  have m200 := z200.mem
  have k204 := k200.put z200 (by unfold Guard;decide)
  have b204 : s204.mem = s.mem := by rw [m200];exact b200
  obtain ⟨u208,s208,h208,p204,m204,r204⟩ := jump204 h204 (2^64 ≤ sum.toNat+w.amount.toNat) (by rw [x200,z200.other 5 (by decide),x196];exact carry _ _)
  have k208 : Held e s208 := fun d hd ne => (r204 _).trans (k204 d hd ne)
  have b208 : s208.mem = s.mem := by rw [m204];exact b204
  exact ⟨_,
    _,
    h208,
    ((p196.join p200).join p204),
    b208,
    k208,
    (by rw [r204 10, z200.other 10 (by decide), z196.other 10 (by decide), g10]),
    (by rw [r204 12, z200.other 12 (by decide), z196.other 12 (by decide), g12]),
    (by rw [r204 14, z200.other 14 (by decide), z196.other 14 (by decide), g14]),
    (by rw [r204 28, z200.other 28 (by decide), z196.other 28 (by decide), g28]),
    (by rw [r204 31, z200.other 31 (by decide), z196.other 31 (by decide), g31]),
    (by rw [r204 6, z200.other 6 (by decide), z196.other 6 (by decide), g6]),
    (by rw [r204 7, z200.other 7 (by decide), z196.other 7 (by decide), g7]),
    (by rw [r204 29, z200.other 29 (by decide), z196.other 29 (by decide), g29]),
    (by rw [r204 30, z200.other 30 (by decide), z196.other 30 (by decide), g30]),
    (by rw [r204 15, z200.other 15 (by decide), z196.other 15 (by decide), g15]),
    (by rw [r204 17, z200.other 17 (by decide), z196.other 17 (by decide), g17]),
    (by rw [r204 11, x200]),
    (by rw [r204 13, z200.other 13 (by decide), z196.other 13 (by decide), g13]),
    (by rw [r204 16, z200.other 16 (by decide), z196.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
