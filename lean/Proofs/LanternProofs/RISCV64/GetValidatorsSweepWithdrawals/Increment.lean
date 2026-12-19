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

def incrementLog (e : Env) (a : Args) : List Event := [
    rwEvent e 596 false (a.out+8) 8,
    quiet e 600,
    rwEvent e 604 true (a.out+8) 8,
    quiet e 608]


theorem runIncrement (ha : admitted e m a) (he : Entry m a)
    (inc : k+1 < 2^64) (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 596 u s)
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
    ∃ v t, Ready e a.mode 104 v t ∧
      Segment e u s v t (incrementLog e a) ∧
      Published m a t.mem ws next (k+1) ∧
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
  let s596 := s
  have h596 : Ready e a.mode 596 u s596 := h
  have k596 : Held e s596 := keep
  have b596 : s596.mem = s.mem := rfl
  obtain ⟨u600,s600,h600,p596,z596⟩ := load8 h596 (by decide) (by decide)
    5 (by decide) 14 8 (by generalize a.mode = pr; cases pr <;> decide) (decode596 a.mode _ h596.board) (a.out+8) (outSpan he (off:=8) (by decide) (by decide)).fit ((outSpan he (off:=8) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=8) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 8).symm)
  have x596 : s600.reg 5 = addr (k) :=
    z596.value.trans (congrArg addr (show readLE s596.mem (a.out+8) 8 = k from by rw [b596];exact pub.done.2))
  have m596 := z596.mem
  have k600 := k596.put z596 (by unfold Guard;decide)
  have b600 : s600.mem = s.mem := by rw [m596]
  obtain ⟨u604,s604,h604,p600,z600⟩ := writeReg h600 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode600 a.mode _ h600.board) (lantern_store_size.retireAddi _ _ h600.agree h600.board 5 5 1) rfl 5 (by decide)
    (s600.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h600.pc,h600.sp,rfl,rfl⟩)
  have x600 : s604.reg 5 = addr (k+1) := by rw [z600.value,x596];exact (BitVec.ofNat_add k 1).symm
  have m600 := z600.mem
  have k604 := k600.put z600 (by unfold Guard;decide)
  have b604 : s604.mem = s.mem := by rw [m600];exact b600
  obtain ⟨u608,s608,h608,p604,r604,wr604⟩ := storeOutput ha h604 (by decide) (by decide)
    5 14 8 (by generalize a.mode = pr; cases pr <;> decide) (decode604 a.mode _ h604.board)
    (outSpan he (off:=8) (by decide) (by decide)).fit ((outSpan he (off:=8) (by decide) (by decide)).aligned rfl) (by rw [z600.other 14 (by decide),z596.other 14 (by decide),g14];exact (BitVec.ofNat_add (a.out) 8).symm)
    (outSpan he (off:=8) (by decide) (by decide)).wr (x:=k+1) x600 inc
  have k608 : Held e s608 := fun d hd ne => (r604 _).trans (k604 d hd ne)
  rw [b604] at wr604
  have b608 := wr604
  obtain ⟨u612,s612,h612,p608,m608,r608⟩ := jump608 h608
  have k612 : Held e s612 := fun d hd ne => (r608 _).trans (k608 d hd ne)
  have b612 := b608
  rw [← show s612.mem = s608.mem by rw [m608]] at b612
  exact ⟨_,
    _,
    h612,
    (((p596.join p600).join p604).join p608),
    processed he pub small b612,
    k612,
    (by rw [r608 10, r604 10, z600.other 10 (by decide), z596.other 10 (by decide), g10]),
    (by rw [r608 12, r604 12, z600.other 12 (by decide), z596.other 12 (by decide), g12]),
    (by rw [r608 14, r604 14, z600.other 14 (by decide), z596.other 14 (by decide), g14]),
    (by rw [r608 28, r604 28, z600.other 28 (by decide), z596.other 28 (by decide), g28]),
    (by rw [r608 31, r604 31, z600.other 31 (by decide), z596.other 31 (by decide), g31]),
    (by rw [r608 6, r604 6, z600.other 6 (by decide), z596.other 6 (by decide), g6]),
    (by rw [r608 7, r604 7, z600.other 7 (by decide), z596.other 7 (by decide), g7]),
    (by rw [r608 29, r604 29, z600.other 29 (by decide), z596.other 29 (by decide), g29]),
    (by rw [r608 30, r604 30, z600.other 30 (by decide), z596.other 30 (by decide), g30]),
    (by rw [r608 15, r604 15, z600.other 15 (by decide), z596.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
