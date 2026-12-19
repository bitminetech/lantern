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

def payLog (e : Env) (a : Args) (pos : Nat) : List Event := [
    quiet e 384,
    rwEvent e 388 true (dest a pos+40) 8,
    quiet e 392,
    rwEvent e 396 true (a.out+0) 8,
    rwEvent e 400 true (dest a pos+48) 8,
    rwEvent e 404 true (dest a pos+80) 8,
    rwEvent e 408 true (dest a pos+72) 8]


theorem runPay (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    {amount : UInt64} (succ : next.toNat+1 < 2^64)
    (h : Ready e a.mode 384 u s)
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
    (g11 : s.reg 11 = addr (amount.toNat))
    (g13 : s.reg 13 = addr (source a idx))
    (g16 : s.reg 16 = addr (dest a pos))
    (g5 : s.reg 5 = addr (next.toNat+1)) :
    ∃ v t, Ready e a.mode 412 v t ∧
      Segment e u s v t (payLog e a pos) ∧
      Change s.mem t.mem (opened a pos idx next amount true) ∧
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
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (dest a pos) := by
  let s384 := s
  have h384 : Ready e a.mode 384 u s384 := h
  have k384 : Held e s384 := keep
  have b384 : s384.mem = s.mem := rfl
  have wide := he.outFit
  have upto := inside a
  unfold Fits at wide
  obtain ⟨u388,s388,h388,p384,z384⟩ := writeReg h384 (by decide) (by decide) (addi 5 5 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode384 a.mode _ h384.board) (lantern_store_size.retireAddi _ _ h384.agree h384.board 5 5 4095) rfl 5 (by decide)
    (s384.reg 5 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h384.pc,h384.sp,rfl,rfl⟩)
  have x384 : s388.reg 5 = addr (next.toNat) := by rw [z384.value,g5];rw [show addr (next.toNat+1) = addr next.toNat + addr 1 from BitVec.ofNat_add _ 1,BitVec.add_assoc];exact BitVec.add_zero _
  have m384 := z384.mem
  have k388 := k384.put z384 (by unfold Guard;decide)
  have b388 : s388.mem = s.mem := by rw [m384]
  obtain ⟨u392,s392,h392,p388,r388,wr388⟩ := storeOutput ha h388 (by decide) (by decide)
    5 16 40 (by generalize a.mode = pr; cases pr <;> decide) (decode388 a.mode _ h388.board)
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=40) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [z384.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 40).symm)
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).wr (x:=next.toNat) x384 (UInt64.toNat_lt _)
  have k392 : Held e s392 := fun d hd ne => (r388 _).trans (k388 d hd ne)
  rw [b388] at wr388
  have b392 := (beginChange s.mem).push wr388 (by simp) (by simp)
  obtain ⟨u396,s396,h396,p392,z392⟩ := writeReg h392 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode392 a.mode _ h392.board) (lantern_store_size.retireAddi _ _ h392.agree h392.board 5 5 1) rfl 5 (by decide)
    (s392.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h392.pc,h392.sp,rfl,rfl⟩)
  have x392 : s396.reg 5 = addr (next.toNat+1) := by rw [z392.value,r388 5,x384];exact (BitVec.ofNat_add next.toNat 1).symm
  have m392 := z392.mem
  have k396 := k392.put z392 (by unfold Guard;decide)
  have b396 := b392
  rw [← show s396.mem = s392.mem by rw [m392]] at b396
  obtain ⟨u400,s400,h400,p396,r396,wr396⟩ := storeOutput ha h396 (by decide) (by decide)
    5 14 0 (by generalize a.mode = pr; cases pr <;> decide) (decode396 a.mode _ h396.board)
    (outSpan he (off:=0) (by decide) (by decide)).fit ((outSpan he (off:=0) (by decide) (by decide)).aligned rfl) (by rw [z392.other 14 (by decide),r388 14,z384.other 14 (by decide),g14];exact BitVec.add_zero _)
    (outSpan he (off:=0) (by decide) (by decide)).wr (x:=next.toNat+1) x392 succ
  have k400 : Held e s400 := fun d hd ne => (r396 _).trans (k396 d hd ne)
  have b400 := b396.push wr396 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨u404,s404,h404,p400,r400,wr400⟩ := storeOutput ha h400 (by decide) (by decide)
    17 16 48 (by generalize a.mode = pr; cases pr <;> decide) (decode400 a.mode _ h400.board)
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=48) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [r396 16,z392.other 16 (by decide),r388 16,z384.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 48).symm)
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).wr (x:=(named idx).toNat) (by rw [r396 17, z392.other 17 (by decide), r388 17, z384.other 17 (by decide), g17]) (UInt64.toNat_lt _)
  have k404 : Held e s404 := fun d hd ne => (r400 _).trans (k400 d hd ne)
  have b404 := b400.push wr400 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨u408,s408,h408,p404,r404,wr404⟩ := storeOutput ha h404 (by decide) (by decide)
    11 16 80 (by generalize a.mode = pr; cases pr <;> decide) (decode404 a.mode _ h404.board)
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=80) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [r400 16,r396 16,z392.other 16 (by decide),r388 16,z384.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 80).symm)
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).wr (x:=amount.toNat) (by rw [r400 11, r396 11, z392.other 11 (by decide), r388 11, z384.other 11 (by decide), g11]) (UInt64.toNat_lt _)
  have k408 : Held e s408 := fun d hd ne => (r404 _).trans (k404 d hd ne)
  have b408 := b404.push wr404 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨u412,s412,h412,p408,r408,wr408⟩ := storeOutput ha h408 (by decide) (by decide)
    0 16 72 (by generalize a.mode = pr; cases pr <;> decide) (decode408 a.mode _ h408.board)
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=72) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [r404 16,r400 16,r396 16,z392.other 16 (by decide),r388 16,z384.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 72).symm)
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k412 : Held e s412 := fun d hd ne => (r408 _).trans (k408 d hd ne)
  have b412 := b408.push wr408 (by simp [dest];omega) (by simp [Fits,dest];omega)
  exact ⟨_,
    _,
    h412,
    ((((((p384.join p388).join p392).join p396).join p400).join p404).join p408),
    b412,
    k412,
    (by rw [r408 10, r404 10, r400 10, r396 10, z392.other 10 (by decide), r388 10, z384.other 10 (by decide), g10]),
    (by rw [r408 12, r404 12, r400 12, r396 12, z392.other 12 (by decide), r388 12, z384.other 12 (by decide), g12]),
    (by rw [r408 14, r404 14, r400 14, r396 14, z392.other 14 (by decide), r388 14, z384.other 14 (by decide), g14]),
    (by rw [r408 28, r404 28, r400 28, r396 28, z392.other 28 (by decide), r388 28, z384.other 28 (by decide), g28]),
    (by rw [r408 31, r404 31, r400 31, r396 31, z392.other 31 (by decide), r388 31, z384.other 31 (by decide), g31]),
    (by rw [r408 6, r404 6, r400 6, r396 6, z392.other 6 (by decide), r388 6, z384.other 6 (by decide), g6]),
    (by rw [r408 7, r404 7, r400 7, r396 7, z392.other 7 (by decide), r388 7, z384.other 7 (by decide), g7]),
    (by rw [r408 29, r404 29, r400 29, r396 29, z392.other 29 (by decide), r388 29, z384.other 29 (by decide), g29]),
    (by rw [r408 30, r404 30, r400 30, r396 30, z392.other 30 (by decide), r388 30, z384.other 30 (by decide), g30]),
    (by rw [r408 15, r404 15, r400 15, r396 15, z392.other 15 (by decide), r388 15, z384.other 15 (by decide), g15]),
    (by rw [r408 13, r404 13, r400 13, r396 13, z392.other 13 (by decide), r388 13, z384.other 13 (by decide), g13]),
    (by rw [r408 16, r404 16, r400 16, r396 16, z392.other 16 (by decide), r388 16, z384.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
