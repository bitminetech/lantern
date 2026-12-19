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

def fullLog (e : Env) (a : Args) : List Event := [
    rwEvent e 116 false (a.out+32) 8,
    quiet e 120,
    quiet e 124]


theorem runFull (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (valid : a.used ≤ limit a)
    (h : Ready e a.mode 116 u s)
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
    (g15 : s.reg 15 = addr (idx)) :
    ∃ v t, Ready e a.mode (if limit a ≤ ws.size+a.used then 612 else 128) v t ∧
      Segment e u s v t (fullLog e a) ∧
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
      t.reg 15 = addr (idx) := by
  let s116 := s
  have h116 : Ready e a.mode 116 u s116 := h
  have k116 : Held e s116 := keep
  have b116 : s116.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u120,s120,h120,p116,z116⟩ := load8 h116 (by decide) (by decide)
    5 (by decide) 14 32 (by generalize a.mode = pr; cases pr <;> decide) (decode116 a.mode _ h116.board) (a.out+32) (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=32) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 32).symm)
  have x116 : s120.reg 5 = addr (ws.size) :=
    z116.value.trans (congrArg addr (show readLE s116.mem (a.out+32) 8 = ws.size from by rw [b116];exact pub.count.2))
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : s120.mem = s.mem := by rw [m116]
  obtain ⟨u124,s124,h124,p120,z120⟩ := writeReg h120 (by decide) (by decide) (alu 5 5 28 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode120 a.mode _ h120.board) (lantern_store_size.retireAdd _ _ h120.agree h120.board 5 5 28) rfl 5 (by decide)
    (s120.reg 5 + s120.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  have x120 : s124.reg 5 = addr (ws.size+a.used) := by rw [z120.value,x116,z116.other 28 (by decide),g28];exact (BitVec.ofNat_add (ws.size) (a.used)).symm
  have m120 := z120.mem
  have k124 := k120.put z120 (by unfold Guard;decide)
  have b124 : s124.mem = s.mem := by rw [m120];exact b120
  obtain ⟨u128,s128,h128,p124,m124,r124⟩ := jump124 h124 (limit a ≤ ws.size+a.used) (by rw [x120,addrVal (bothLt small valid),z120.other 31 (by decide),z116.other 31 (by decide),g31,addrVal (limitLt a)])
  have k128 : Held e s128 := fun d hd ne => (r124 _).trans (k124 d hd ne)
  have b128 : s128.mem = s.mem := by rw [m124];exact b124
  exact ⟨_,
    _,
    h128,
    ((p116.join p120).join p124),
    b128,
    k128,
    (by rw [r124 10, z120.other 10 (by decide), z116.other 10 (by decide), g10]),
    (by rw [r124 12, z120.other 12 (by decide), z116.other 12 (by decide), g12]),
    (by rw [r124 14, z120.other 14 (by decide), z116.other 14 (by decide), g14]),
    (by rw [r124 28, z120.other 28 (by decide), z116.other 28 (by decide), g28]),
    (by rw [r124 31, z120.other 31 (by decide), z116.other 31 (by decide), g31]),
    (by rw [r124 6, z120.other 6 (by decide), z116.other 6 (by decide), g6]),
    (by rw [r124 7, z120.other 7 (by decide), z116.other 7 (by decide), g7]),
    (by rw [r124 29, z120.other 29 (by decide), z116.other 29 (by decide), g29]),
    (by rw [r124 30, z120.other 30 (by decide), z116.other 30 (by decide), g30]),
    (by rw [r124 15, z120.other 15 (by decide), z116.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
