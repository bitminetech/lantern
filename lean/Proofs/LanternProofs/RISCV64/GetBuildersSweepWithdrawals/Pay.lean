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

def payLog (e : Env) (a : Args) (pos : Nat) : List Event := [
    quiet e 296,
    rwEvent e 300 true (dest a pos+40) 8,
    quiet e 304,
    rwEvent e 308 true (a.out+0) 8,
    rwEvent e 312 true (dest a pos+48) 8,
    rwEvent e 316 true (dest a pos+80) 8,
    rwEvent e 320 true (dest a pos+72) 8]


theorem runPay (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    {amount : UInt64} (succ : next.toNat+1 < 2^64)
    (h : Ready e a.preset 296 u s)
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
    (g11 : s.reg 11 = addr (amount.toNat))
    (g13 : s.reg 13 = addr (source a idx))
    (g16 : s.reg 16 = addr (dest a pos))
    (g5 : s.reg 5 = addr (next.toNat+1)) :
    ∃ v t, Ready e a.preset 324 v t ∧
      Segment e u s v t (payLog e a pos) ∧
      Change s.mem t.mem (opened a pos idx next amount true) ∧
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
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (dest a pos) := by
  let s296 := s
  have h296 : Ready e a.preset 296 u s296 := h
  have k296 : Held e s296 := keep
  have b296 : s296.mem = s.mem := rfl
  have wide := he.outFit
  have upto := inside a
  unfold Fits at wide
  obtain ⟨u300,s300,h300,p296,z296⟩ := writeReg h296 (by decide) (by decide) (addi 5 5 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode296 a.preset _ h296.board) (lantern_store_size.retireAddi _ _ h296.agree h296.board 5 5 4095) rfl 5 (by decide)
    (s296.reg 5 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h296.pc,h296.sp,rfl,rfl⟩)
  have x296 : s300.reg 5 = addr (next.toNat) := by rw [z296.value,g5];rw [show addr (next.toNat+1) = addr next.toNat + addr 1 from BitVec.ofNat_add _ 1,BitVec.add_assoc];exact BitVec.add_zero _
  have m296 := z296.mem
  have k300 := k296.put z296 (by unfold Guard;decide)
  have b300 : s300.mem = s.mem := by rw [m296]
  obtain ⟨u304,s304,h304,p300,r300,wr300⟩ := storeOutput ha h300 (by decide) (by decide)
    5 16 40 (by generalize a.preset = pr; cases pr <;> decide) (decode300 a.preset _ h300.board)
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=40) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [z296.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 40).symm)
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).wr (x:=next.toNat) x296 (UInt64.toNat_lt _)
  have k304 : Held e s304 := fun d hd ne => (r300 _).trans (k300 d hd ne)
  rw [b300] at wr300
  have b304 := (beginChange s.mem).push wr300 (by simp) (by simp)
  obtain ⟨u308,s308,h308,p304,z304⟩ := writeReg h304 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode304 a.preset _ h304.board) (lantern_store_size.retireAddi _ _ h304.agree h304.board 5 5 1) rfl 5 (by decide)
    (s304.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h304.pc,h304.sp,rfl,rfl⟩)
  have x304 : s308.reg 5 = addr (next.toNat+1) := by rw [z304.value,r300 5,x296];exact (BitVec.ofNat_add next.toNat 1).symm
  have m304 := z304.mem
  have k308 := k304.put z304 (by unfold Guard;decide)
  have b308 := b304
  rw [← show s308.mem = s304.mem by rw [m304]] at b308
  obtain ⟨u312,s312,h312,p308,r308,wr308⟩ := storeOutput ha h308 (by decide) (by decide)
    5 14 0 (by generalize a.preset = pr; cases pr <;> decide) (decode308 a.preset _ h308.board)
    (outSpan he (off:=0) (by decide) (by decide)).fit ((outSpan he (off:=0) (by decide) (by decide)).aligned rfl) (by rw [z304.other 14 (by decide),r300 14,z296.other 14 (by decide),g14];exact BitVec.add_zero _)
    (outSpan he (off:=0) (by decide) (by decide)).wr (x:=next.toNat+1) x304 succ
  have k312 : Held e s312 := fun d hd ne => (r308 _).trans (k308 d hd ne)
  have b312 := b308.push wr308 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨u316,s316,h316,p312,r312,wr312⟩ := storeOutput ha h312 (by decide) (by decide)
    17 16 48 (by generalize a.preset = pr; cases pr <;> decide) (decode312 a.preset _ h312.board)
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=48) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [r308 16,z304.other 16 (by decide),r300 16,z296.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 48).symm)
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).wr (x:=(named idx).toNat) (by rw [r308 17, z304.other 17 (by decide), r300 17, z296.other 17 (by decide), g17]) (UInt64.toNat_lt _)
  have k316 : Held e s316 := fun d hd ne => (r312 _).trans (k312 d hd ne)
  have b316 := b312.push wr312 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨u320,s320,h320,p316,r316,wr316⟩ := storeOutput ha h316 (by decide) (by decide)
    11 16 80 (by generalize a.preset = pr; cases pr <;> decide) (decode316 a.preset _ h316.board)
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=80) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [r312 16,r308 16,z304.other 16 (by decide),r300 16,z296.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 80).symm)
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).wr (x:=amount.toNat) (by rw [r312 11, r308 11, z304.other 11 (by decide), r300 11, z296.other 11 (by decide), g11]) (UInt64.toNat_lt _)
  have k320 : Held e s320 := fun d hd ne => (r316 _).trans (k316 d hd ne)
  have b320 := b316.push wr316 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨u324,s324,h324,p320,r320,wr320⟩ := storeOutput ha h320 (by decide) (by decide)
    0 16 72 (by generalize a.preset = pr; cases pr <;> decide) (decode320 a.preset _ h320.board)
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=72) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [r316 16,r312 16,r308 16,z304.other 16 (by decide),r300 16,z296.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 72).symm)
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k324 : Held e s324 := fun d hd ne => (r320 _).trans (k320 d hd ne)
  have b324 := b320.push wr320 (by simp [dest];omega) (by simp [Fits,dest];omega)
  exact ⟨_,
    _,
    h324,
    ((((((p296.join p300).join p304).join p308).join p312).join p316).join p320),
    b324,
    k324,
    (by rw [r320 10, r316 10, r312 10, r308 10, z304.other 10 (by decide), r300 10, z296.other 10 (by decide), g10]),
    (by rw [r320 12, r316 12, r312 12, r308 12, z304.other 12 (by decide), r300 12, z296.other 12 (by decide), g12]),
    (by rw [r320 14, r316 14, r312 14, r308 14, z304.other 14 (by decide), r300 14, z296.other 14 (by decide), g14]),
    (by rw [r320 28, r316 28, r312 28, r308 28, z304.other 28 (by decide), r300 28, z296.other 28 (by decide), g28]),
    (by rw [r320 31, r316 31, r312 31, r308 31, z304.other 31 (by decide), r300 31, z296.other 31 (by decide), g31]),
    (by rw [r320 6, r316 6, r312 6, r308 6, z304.other 6 (by decide), r300 6, z296.other 6 (by decide), g6]),
    (by rw [r320 7, r316 7, r312 7, r308 7, z304.other 7 (by decide), r300 7, z296.other 7 (by decide), g7]),
    (by rw [r320 29, r316 29, r312 29, r308 29, z304.other 29 (by decide), r300 29, z296.other 29 (by decide), g29]),
    (by rw [r320 30, r316 30, r312 30, r308 30, z304.other 30 (by decide), r300 30, z296.other 30 (by decide), g30]),
    (by rw [r320 15, r316 15, r312 15, r308 15, z304.other 15 (by decide), r300 15, z296.other 15 (by decide), g15]),
    (by rw [r320 13, r316 13, r312 13, r308 13, z304.other 13 (by decide), r300 13, z296.other 13 (by decide), g13]),
    (by rw [r320 16, r316 16, r312 16, r308 16, z304.other 16 (by decide), r300 16, z296.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
