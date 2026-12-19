import LanternProofs.ValidatorSweepMatching
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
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
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def payLog (e : Env) (a : Args) (pos : Nat) : List Event := [
    ev e 108 (wr (dest a pos+40) 8),
    ev e 109,
    ev e 110 (wr (a.out+0) 8),
    ev e 111 (wr (dest a pos+48) 8),
    ev e 112 (wr (dest a pos+80) 8),
    ev e 113 (wr (dest a pos+72) 8)]


theorem runPay (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    {amount : UInt64} (succ : next.toNat+1 < 2^64)
    (h : Ready e 108 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx))
    (g6 : get s 6 = addr (dest a pos))
    (g8 : get s 8 = addr (next.toNat)) :
    ∃ t, Ready e 114 t ∧
      Segment e s t (payLog e a pos) ∧
      Change s.mem.read8 t.mem.read8 (opened a pos idx next amount true) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (dest a pos) := by
  let s108 := s
  have h108 : Ready e 108 s108 := h
  have b108 : s108.mem.read8 = s.mem.read8 := rfl
  have wide := he.outFit
  have upto := inside a
  unfold Fits at wide
  obtain ⟨s109,h109,p108,wr108,r108⟩ := publish ha h108 (by decide)
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).wr 8 6 40 rfl
    (by rw [g6];exact (BitVec.ofNat_add (dest a pos) 40).symm) (v:=next.toNat) (UInt64.toNat_lt _) g8
  rw [b108] at wr108
  have b109 := (beginChange s.mem.read8).push wr108 (by simp) (by simp)
  have cpu109 : e.prog.evalInst (immOp .ADD 8 8 0x1) s109 = (put s109 8 (addr (next.toNat+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r108 8,g8];exact congrArg (fun w => (put s109 8 w).advancePC) (BitVec.ofNat_add next.toNat 1).symm
  obtain ⟨s110,h110,p109,x109,r109,m109⟩ := register ha h109 (by decide)
    (op:=immOp .ADD 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu109 [] (Event.mk.injEq .. |>.mpr ⟨h109.pc,h109.sp,rfl,rfl⟩)
  have b110 := b109
  rw [← show s110.mem.read8 = s109.mem.read8 by rw [m109]] at b110
  obtain ⟨s111,h111,p110,wr110,r110⟩ := publish ha h110 (by decide)
    (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr 8 4 0 rfl
    (by rw [r109 4 (by decide) (by decide),r108 4,g4];exact BitVec.add_zero _) (v:=next.toNat+1) succ x109
  have b111 := b110.push wr110 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨s112,h112,p111,wr111,r111⟩ := publish ha h111 (by decide)
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).wr 7 6 48 rfl
    (by rw [r110 6,r109 6 (by decide) (by decide),r108 6,g6];exact (BitVec.ofNat_add (dest a pos) 48).symm) (v:=(named idx).toNat) (UInt64.toNat_lt _) (by rw [r110 7, r109 7 (by decide) (by decide), r108 7, g7];rfl)
  have b112 := b111.push wr111 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨s113,h113,p112,wr112,r112⟩ := publish ha h112 (by decide)
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).wr 1 6 80 rfl
    (by rw [r111 6,r110 6,r109 6 (by decide) (by decide),r108 6,g6];exact (BitVec.ofNat_add (dest a pos) 80).symm) (v:=amount.toNat) (UInt64.toNat_lt _) (by rw [r111 1, r110 1, r109 1 (by decide) (by decide), r108 1, g1];rfl)
  have b113 := b112.push wr112 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨s114,h114,p113,wr113,r113⟩ := publish ha h113 (by decide)
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).wr 31 6 72 rfl
    (by rw [r112 6,r111 6,r110 6,r109 6 (by decide) (by decide),r108 6,g6];exact (BitVec.ofNat_add (dest a pos) 72).symm) (v:=0) (by decide) (by rfl)
  have b114 := b113.push wr113 (by simp [dest];omega) (by simp [Fits,dest];omega)
  exact ⟨_,
    h114,
    (((((p108.join p109).join p110).join p111).join p112).join p113),
    b114,
    (by rw [r113 0, r112 0, r111 0, r110 0, r109 0 (by decide) (by decide), r108 0, g0]),
    (by rw [r113 2, r112 2, r111 2, r110 2, r109 2 (by decide) (by decide), r108 2, g2]),
    (by rw [r113 4, r112 4, r111 4, r110 4, r109 4 (by decide) (by decide), r108 4, g4]),
    (by rw [r113 11, r112 11, r111 11, r110 11, r109 11 (by decide) (by decide), r108 11, g11]),
    (by rw [r113 9, r112 9, r111 9, r110 9, r109 9 (by decide) (by decide), r108 9, g9]),
    (by rw [r113 10, r112 10, r111 10, r110 10, r109 10 (by decide) (by decide), r108 10, g10]),
    (by rw [r113 12, r112 12, r111 12, r110 12, r109 12 (by decide) (by decide), r108 12, g12]),
    (by rw [r113 13, r112 13, r111 13, r110 13, r109 13 (by decide) (by decide), r108 13, g13]),
    (by rw [r113 5, r112 5, r111 5, r110 5, r109 5 (by decide) (by decide), r108 5, g5]),
    (by rw [r113 3, r112 3, r111 3, r110 3, r109 3 (by decide) (by decide), r108 3, g3]),
    (by rw [r113 6, r112 6, r111 6, r110 6, r109 6 (by decide) (by decide), r108 6, g6])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
