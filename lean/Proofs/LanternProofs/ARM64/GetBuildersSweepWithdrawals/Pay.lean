import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def payLog (e : Env) (a : Args) (pos : Nat) : List Event := [
    ev e 83 (wr (dest a pos+40) 8),
    ev e 84,
    ev e 85 (wr (a.out+0) 8),
    ev e 86 (wr (dest a pos+48) 8),
    ev e 87 (wr (dest a pos+80) 8),
    ev e 88 (wr (dest a pos+72) 8)]


theorem runPay (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    {amount : UInt64} (succ : next.toNat+1 < 2^64)
    (h : Ready e 83 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx))
    (g6 : get s 6 = addr (dest a pos))
    (g8 : get s 8 = addr (next.toNat)) :
    ∃ t, Ready e 89 t ∧
      Segment e s t (payLog e a pos) ∧
      Change s.mem.read8 t.mem.read8 (opened a pos idx next amount true) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (dest a pos) := by
  let s83 := s
  have h83 : Ready e 83 s83 := h
  have b83 : s83.mem.read8 = s.mem.read8 := rfl
  have wide := he.outFit
  have upto := inside a
  unfold Fits at wide
  obtain ⟨s84,h84,p83,wr83,r83⟩ := publish ha h83 (by decide)
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).wr 8 6 40 rfl
    (by rw [g6];exact (BitVec.ofNat_add (dest a pos) 40).symm) (v:=next.toNat) (UInt64.toNat_lt _) g8
  rw [b83] at wr83
  have b84 := (beginChange s.mem.read8).push wr83 (by simp) (by simp)
  have cpu84 : e.prog.evalInst (immOp .ADD 8 8 0x1) s84 = (put s84 8 (addr (next.toNat+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r83 8,g8];exact congrArg (fun w => (put s84 8 w).advancePC) (BitVec.ofNat_add next.toNat 1).symm
  obtain ⟨s85,h85,p84,x84,r84,m84⟩ := register ha h84 (by decide)
    (op:=immOp .ADD 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu84 [] (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have b85 := b84
  rw [← show s85.mem.read8 = s84.mem.read8 by rw [m84]] at b85
  obtain ⟨s86,h86,p85,wr85,r85⟩ := publish ha h85 (by decide)
    (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr 8 4 0 rfl
    (by rw [r84 4 (by decide) (by decide),r83 4,g4];exact BitVec.add_zero _) (v:=next.toNat+1) succ x84
  have b86 := b85.push wr85 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨s87,h87,p86,wr86,r86⟩ := publish ha h86 (by decide)
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).wr 7 6 48 rfl
    (by rw [r85 6,r84 6 (by decide) (by decide),r83 6,g6];exact (BitVec.ofNat_add (dest a pos) 48).symm) (v:=(named idx).toNat) (UInt64.toNat_lt _) (by rw [r85 7, r84 7 (by decide) (by decide), r83 7, g7];rfl)
  have b87 := b86.push wr86 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨s88,h88,p87,wr87,r87⟩ := publish ha h87 (by decide)
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).wr 1 6 80 rfl
    (by rw [r86 6,r85 6,r84 6 (by decide) (by decide),r83 6,g6];exact (BitVec.ofNat_add (dest a pos) 80).symm) (v:=amount.toNat) (UInt64.toNat_lt _) (by rw [r86 1, r85 1, r84 1 (by decide) (by decide), r83 1, g1];rfl)
  have b88 := b87.push wr87 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨s89,h89,p88,wr88,r88⟩ := publish ha h88 (by decide)
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).wr 31 6 72 rfl
    (by rw [r87 6,r86 6,r85 6,r84 6 (by decide) (by decide),r83 6,g6];exact (BitVec.ofNat_add (dest a pos) 72).symm) (v:=0) (by decide) (by rfl)
  have b89 := b88.push wr88 (by simp [dest];omega) (by simp [Fits,dest];omega)
  exact ⟨_,
    h89,
    (((((p83.join p84).join p85).join p86).join p87).join p88),
    b89,
    (by rw [r88 0, r87 0, r86 0, r85 0, r84 0 (by decide) (by decide), r83 0, g0]),
    (by rw [r88 2, r87 2, r86 2, r85 2, r84 2 (by decide) (by decide), r83 2, g2]),
    (by rw [r88 4, r87 4, r86 4, r85 4, r84 4 (by decide) (by decide), r83 4, g4]),
    (by rw [r88 11, r87 11, r86 11, r85 11, r84 11 (by decide) (by decide), r83 11, g11]),
    (by rw [r88 9, r87 9, r86 9, r85 9, r84 9 (by decide) (by decide), r83 9, g9]),
    (by rw [r88 10, r87 10, r86 10, r85 10, r84 10 (by decide) (by decide), r83 10, g10]),
    (by rw [r88 12, r87 12, r86 12, r85 12, r84 12 (by decide) (by decide), r83 12, g12]),
    (by rw [r88 13, r87 13, r86 13, r85 13, r84 13 (by decide) (by decide), r83 13, g13]),
    (by rw [r88 5, r87 5, r86 5, r85 5, r84 5 (by decide) (by decide), r83 5, g5]),
    (by rw [r88 3, r87 3, r86 3, r85 3, r84 3 (by decide) (by decide), r83 3, g3]),
    (by rw [r88 6, r87 6, r86 6, r85 6, r84 6 (by decide) (by decide), r83 6, g6])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
