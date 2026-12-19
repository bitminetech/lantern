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

def payLog (e : Env) (a : Args) (pos : Nat) : List Event := [
    quiet e 368,
    rwEvent e 372 true (dest a pos+40) 8,
    quiet e 376,
    rwEvent e 380 true (a.out+0) 8,
    rwEvent e 384 true (dest a pos+48) 8,
    rwEvent e 388 true (dest a pos+80) 8,
    rwEvent e 392 true (dest a pos+72) 8]


theorem runPay (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    {amount : UInt64} (succ : next.toNat+1 < 2^64)
    (h : Ready e a.mode 368 u s)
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
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (amount.toNat))
    (g13 : s.reg 13 = addr (source a idx))
    (g16 : s.reg 16 = addr (dest a pos))
    (g5 : s.reg 5 = addr (next.toNat+1)) :
    ∃ v t, Ready e a.mode 396 v t ∧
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
      t.reg 29 = addr (a.queued) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (pending a k) ∧
      t.reg 13 = addr (source a idx) ∧
      t.reg 16 = addr (dest a pos) := by
  let s368 := s
  have h368 : Ready e a.mode 368 u s368 := h
  have k368 : Held e s368 := keep
  have b368 : s368.mem = s.mem := rfl
  have wide := he.outFit
  have upto := inside a
  unfold Fits at wide
  obtain ⟨u372,s372,h372,p368,z368⟩ := writeReg h368 (by decide) (by decide) (addi 5 5 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode368 a.mode _ h368.board) (lantern_store_size.retireAddi _ _ h368.agree h368.board 5 5 4095) rfl 5 (by decide)
    (s368.reg 5 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h368.pc,h368.sp,rfl,rfl⟩)
  have x368 : s372.reg 5 = addr (next.toNat) := by rw [z368.value,g5];rw [show addr (next.toNat+1) = addr next.toNat + addr 1 from BitVec.ofNat_add _ 1,BitVec.add_assoc];exact BitVec.add_zero _
  have m368 := z368.mem
  have k372 := k368.put z368 (by unfold Guard;decide)
  have b372 : s372.mem = s.mem := by rw [m368]
  obtain ⟨u376,s376,h376,p372,r372,wr372⟩ := storeOutput ha h372 (by decide) (by decide)
    5 16 40 (by generalize a.mode = pr; cases pr <;> decide) (decode372 a.mode _ h372.board)
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=40) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [z368.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 40).symm)
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).wr (x:=next.toNat) x368 (UInt64.toNat_lt _)
  have k376 : Held e s376 := fun d hd ne => (r372 _).trans (k372 d hd ne)
  rw [b372] at wr372
  have b376 := (beginChange s.mem).push wr372 (by simp) (by simp)
  obtain ⟨u380,s380,h380,p376,z376⟩ := writeReg h376 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode376 a.mode _ h376.board) (lantern_store_size.retireAddi _ _ h376.agree h376.board 5 5 1) rfl 5 (by decide)
    (s376.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h376.pc,h376.sp,rfl,rfl⟩)
  have x376 : s380.reg 5 = addr (next.toNat+1) := by rw [z376.value,r372 5,x368];exact (BitVec.ofNat_add next.toNat 1).symm
  have m376 := z376.mem
  have k380 := k376.put z376 (by unfold Guard;decide)
  have b380 := b376
  rw [← show s380.mem = s376.mem by rw [m376]] at b380
  obtain ⟨u384,s384,h384,p380,r380,wr380⟩ := storeOutput ha h380 (by decide) (by decide)
    5 14 0 (by generalize a.mode = pr; cases pr <;> decide) (decode380 a.mode _ h380.board)
    (outSpan he (off:=0) (by decide) (by decide)).fit ((outSpan he (off:=0) (by decide) (by decide)).aligned rfl) (by rw [z376.other 14 (by decide),r372 14,z368.other 14 (by decide),g14];exact BitVec.add_zero _)
    (outSpan he (off:=0) (by decide) (by decide)).wr (x:=next.toNat+1) x376 succ
  have k384 : Held e s384 := fun d hd ne => (r380 _).trans (k380 d hd ne)
  have b384 := b380.push wr380 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨u388,s388,h388,p384,r384,wr384⟩ := storeOutput ha h384 (by decide) (by decide)
    17 16 48 (by generalize a.mode = pr; cases pr <;> decide) (decode384 a.mode _ h384.board)
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=48) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [r380 16,z376.other 16 (by decide),r372 16,z368.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 48).symm)
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).wr (x:=(named idx).toNat) (by rw [r380 17, z376.other 17 (by decide), r372 17, z368.other 17 (by decide), g17]) (UInt64.toNat_lt _)
  have k388 : Held e s388 := fun d hd ne => (r384 _).trans (k384 d hd ne)
  have b388 := b384.push wr384 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨u392,s392,h392,p388,r388,wr388⟩ := storeOutput ha h388 (by decide) (by decide)
    11 16 80 (by generalize a.mode = pr; cases pr <;> decide) (decode388 a.mode _ h388.board)
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=80) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [r384 16,r380 16,z376.other 16 (by decide),r372 16,z368.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 80).symm)
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).wr (x:=amount.toNat) (by rw [r384 11, r380 11, z376.other 11 (by decide), r372 11, z368.other 11 (by decide), g11]) (UInt64.toNat_lt _)
  have k392 : Held e s392 := fun d hd ne => (r388 _).trans (k388 d hd ne)
  have b392 := b388.push wr388 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨u396,s396,h396,p392,r392,wr392⟩ := storeOutput ha h392 (by decide) (by decide)
    0 16 72 (by generalize a.mode = pr; cases pr <;> decide) (decode392 a.mode _ h392.board)
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).fit ((destSpan he space (off:=72) (n:=8) (by decide) (by decide)).aligned rfl) (by rw [r388 16,r384 16,r380 16,z376.other 16 (by decide),r372 16,z368.other 16 (by decide),g16];exact (BitVec.ofNat_add (dest a pos) 72).symm)
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k396 : Held e s396 := fun d hd ne => (r392 _).trans (k392 d hd ne)
  have b396 := b392.push wr392 (by simp [dest];omega) (by simp [Fits,dest];omega)
  exact ⟨_,
    _,
    h396,
    ((((((p368.join p372).join p376).join p380).join p384).join p388).join p392),
    b396,
    k396,
    (by rw [r392 10, r388 10, r384 10, r380 10, z376.other 10 (by decide), r372 10, z368.other 10 (by decide), g10]),
    (by rw [r392 12, r388 12, r384 12, r380 12, z376.other 12 (by decide), r372 12, z368.other 12 (by decide), g12]),
    (by rw [r392 14, r388 14, r384 14, r380 14, z376.other 14 (by decide), r372 14, z368.other 14 (by decide), g14]),
    (by rw [r392 28, r388 28, r384 28, r380 28, z376.other 28 (by decide), r372 28, z368.other 28 (by decide), g28]),
    (by rw [r392 31, r388 31, r384 31, r380 31, z376.other 31 (by decide), r372 31, z368.other 31 (by decide), g31]),
    (by rw [r392 6, r388 6, r384 6, r380 6, z376.other 6 (by decide), r372 6, z368.other 6 (by decide), g6]),
    (by rw [r392 7, r388 7, r384 7, r380 7, z376.other 7 (by decide), r372 7, z368.other 7 (by decide), g7]),
    (by rw [r392 29, r388 29, r384 29, r380 29, z376.other 29 (by decide), r372 29, z368.other 29 (by decide), g29]),
    (by rw [r392 30, r388 30, r384 30, r380 30, z376.other 30 (by decide), r372 30, z368.other 30 (by decide), g30]),
    (by rw [r392 15, r388 15, r384 15, r380 15, z376.other 15 (by decide), r372 15, z368.other 15 (by decide), g15]),
    (by rw [r392 13, r388 13, r384 13, r380 13, z376.other 13 (by decide), r372 13, z368.other 13 (by decide), g13]),
    (by rw [r392 16, r388 16, r384 16, r380 16, z376.other 16 (by decide), r372 16, z368.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
