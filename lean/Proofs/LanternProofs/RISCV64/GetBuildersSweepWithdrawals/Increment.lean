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

def incrementLog (e : Env) (a : Args) : List Event := [
    rwEvent e 508 false (a.out+8) 8,
    quiet e 512,
    rwEvent e 516 true (a.out+8) 8,
    quiet e 520]


theorem runIncrement (ha : admitted e m a) (he : Entry m a)
    (inc : k+1 < 2^64) (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.preset 508 u s)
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
    (g15 : s.reg 15 = addr (idx)) :
    ∃ v t, Ready e a.preset 88 v t ∧
      Segment e u s v t (incrementLog e a) ∧
      Published m a t.mem ws next (k+1) ∧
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
      t.reg 15 = addr (idx) := by
  let s508 := s
  have h508 : Ready e a.preset 508 u s508 := h
  have k508 : Held e s508 := keep
  have b508 : s508.mem = s.mem := rfl
  obtain ⟨u512,s512,h512,p508,z508⟩ := load8 h508 (by decide) (by decide)
    5 (by decide) 14 8 (by generalize a.preset = pr; cases pr <;> decide) (decode508 a.preset _ h508.board) (a.out+8) (outSpan he (off:=8) (by decide) (by decide)).fit ((outSpan he (off:=8) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=8) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 8).symm)
  have x508 : s512.reg 5 = addr (k) :=
    z508.value.trans (congrArg addr (show readLE s508.mem (a.out+8) 8 = k from by rw [b508];exact pub.done.2))
  have m508 := z508.mem
  have k512 := k508.put z508 (by unfold Guard;decide)
  have b512 : s512.mem = s.mem := by rw [m508]
  obtain ⟨u516,s516,h516,p512,z512⟩ := writeReg h512 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode512 a.preset _ h512.board) (lantern_store_size.retireAddi _ _ h512.agree h512.board 5 5 1) rfl 5 (by decide)
    (s512.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h512.pc,h512.sp,rfl,rfl⟩)
  have x512 : s516.reg 5 = addr (k+1) := by rw [z512.value,x508];exact (BitVec.ofNat_add k 1).symm
  have m512 := z512.mem
  have k516 := k512.put z512 (by unfold Guard;decide)
  have b516 : s516.mem = s.mem := by rw [m512];exact b512
  obtain ⟨u520,s520,h520,p516,r516,wr516⟩ := storeOutput ha h516 (by decide) (by decide)
    5 14 8 (by generalize a.preset = pr; cases pr <;> decide) (decode516 a.preset _ h516.board)
    (outSpan he (off:=8) (by decide) (by decide)).fit ((outSpan he (off:=8) (by decide) (by decide)).aligned rfl) (by rw [z512.other 14 (by decide),z508.other 14 (by decide),g14];exact (BitVec.ofNat_add (a.out) 8).symm)
    (outSpan he (off:=8) (by decide) (by decide)).wr (x:=k+1) x512 inc
  have k520 : Held e s520 := fun d hd ne => (r516 _).trans (k516 d hd ne)
  rw [b516] at wr516
  have b520 := wr516
  obtain ⟨u524,s524,h524,p520,m520,r520⟩ := jump520 h520
  have k524 : Held e s524 := fun d hd ne => (r520 _).trans (k520 d hd ne)
  have b524 := b520
  rw [← show s524.mem = s520.mem by rw [m520]] at b524
  exact ⟨_,
    _,
    h524,
    (((p508.join p512).join p516).join p520),
    processed he pub small b524,
    k524,
    (by rw [r520 10, r516 10, z512.other 10 (by decide), z508.other 10 (by decide), g10]),
    (by rw [r520 12, r516 12, z512.other 12 (by decide), z508.other 12 (by decide), g12]),
    (by rw [r520 14, r516 14, z512.other 14 (by decide), z508.other 14 (by decide), g14]),
    (by rw [r520 28, r516 28, z512.other 28 (by decide), z508.other 28 (by decide), g28]),
    (by rw [r520 31, r516 31, z512.other 31 (by decide), z508.other 31 (by decide), g31]),
    (by rw [r520 6, r516 6, z512.other 6 (by decide), z508.other 6 (by decide), g6]),
    (by rw [r520 7, r516 7, z512.other 7 (by decide), z508.other 7 (by decide), g7]),
    (by rw [r520 29, r516 29, z512.other 29 (by decide), z508.other 29 (by decide), g29]),
    (by rw [r520 30, r516 30, z512.other 30 (by decide), z508.other 30 (by decide), g30]),
    (by rw [r520 15, r516 15, z512.other 15 (by decide), z508.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
