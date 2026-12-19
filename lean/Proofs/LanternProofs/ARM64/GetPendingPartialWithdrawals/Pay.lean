import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.GetPendingPartialWithdrawals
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
    ev e 106 (wr (dest a pos+40) 8),
    ev e 107,
    ev e 108 (wr (a.out+0) 8),
    ev e 109 (wr (dest a pos+48) 8),
    ev e 110 (wr (dest a pos+80) 8),
    ev e 111 (wr (dest a pos+72) 8)]


theorem runPay (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    {amount : UInt64} (succ : next.toNat+1 < 2^64)
    (h : Ready e 106 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx))
    (g6 : get s 6 = addr (dest a pos))
    (g8 : get s 8 = addr (next.toNat)) :
    ∃ t, Ready e 112 t ∧
      Segment e s t (payLog e a pos) ∧
      Change s.mem.read8 t.mem.read8 (opened a pos idx next amount true) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) ∧
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (dest a pos) := by
  let s106 := s
  have h106 : Ready e 106 s106 := h
  have b106 : s106.mem.read8 = s.mem.read8 := rfl
  have wide := he.outFit
  have upto := inside a
  unfold Fits at wide
  obtain ⟨s107,h107,p106,wr106,r106⟩ := publish ha h106 (by decide)
    (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).wr 8 6 40 rfl
    (by rw [g6];exact (BitVec.ofNat_add (dest a pos) 40).symm) (v:=next.toNat) (UInt64.toNat_lt _) g8
  rw [b106] at wr106
  have b107 := (beginChange s.mem.read8).push wr106 (by simp) (by simp)
  have cpu107 : e.prog.evalInst (immOp .ADD 8 8 0x1) s107 = (put s107 8 (addr (next.toNat+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r106 8,g8];exact congrArg (fun w => (put s107 8 w).advancePC) (BitVec.ofNat_add next.toNat 1).symm
  obtain ⟨s108,h108,p107,x107,r107,m107⟩ := register ha h107 (by decide)
    (op:=immOp .ADD 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu107 [] (Event.mk.injEq .. |>.mpr ⟨h107.pc,h107.sp,rfl,rfl⟩)
  have b108 := b107
  rw [← show s108.mem.read8 = s107.mem.read8 by rw [m107]] at b108
  obtain ⟨s109,h109,p108,wr108,r108⟩ := publish ha h108 (by decide)
    (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr 8 4 0 rfl
    (by rw [r107 4 (by decide) (by decide),r106 4,g4];exact BitVec.add_zero _) (v:=next.toNat+1) succ x107
  have b109 := b108.push wr108 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨s110,h110,p109,wr109,r109⟩ := publish ha h109 (by decide)
    (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).wr 7 6 48 rfl
    (by rw [r108 6,r107 6 (by decide) (by decide),r106 6,g6];exact (BitVec.ofNat_add (dest a pos) 48).symm) (v:=(named idx).toNat) (UInt64.toNat_lt _) (by rw [r108 7, r107 7 (by decide) (by decide), r106 7, g7];rfl)
  have b110 := b109.push wr109 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨s111,h111,p110,wr110,r110⟩ := publish ha h110 (by decide)
    (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).wr 1 6 80 rfl
    (by rw [r109 6,r108 6,r107 6 (by decide) (by decide),r106 6,g6];exact (BitVec.ofNat_add (dest a pos) 80).symm) (v:=amount.toNat) (UInt64.toNat_lt _) (by rw [r109 1, r108 1, r107 1 (by decide) (by decide), r106 1, g1];rfl)
  have b111 := b110.push wr110 (by simp [dest];omega) (by simp [Fits,dest];omega)
  obtain ⟨s112,h112,p111,wr111,r111⟩ := publish ha h111 (by decide)
    (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).wr 31 6 72 rfl
    (by rw [r110 6,r109 6,r108 6,r107 6 (by decide) (by decide),r106 6,g6];exact (BitVec.ofNat_add (dest a pos) 72).symm) (v:=0) (by decide) (by rfl)
  have b112 := b111.push wr111 (by simp [dest];omega) (by simp [Fits,dest];omega)
  exact ⟨_,
    h112,
    (((((p106.join p107).join p108).join p109).join p110).join p111),
    b112,
    (by rw [r111 0, r110 0, r109 0, r108 0, r107 0 (by decide) (by decide), r106 0, g0]),
    (by rw [r111 2, r110 2, r109 2, r108 2, r107 2 (by decide) (by decide), r106 2, g2]),
    (by rw [r111 4, r110 4, r109 4, r108 4, r107 4 (by decide) (by decide), r106 4, g4]),
    (by rw [r111 11, r110 11, r109 11, r108 11, r107 11 (by decide) (by decide), r106 11, g11]),
    (by rw [r111 9, r110 9, r109 9, r108 9, r107 9 (by decide) (by decide), r106 9, g9]),
    (by rw [r111 10, r110 10, r109 10, r108 10, r107 10 (by decide) (by decide), r106 10, g10]),
    (by rw [r111 12, r110 12, r109 12, r108 12, r107 12 (by decide) (by decide), r106 12, g12]),
    (by rw [r111 13, r110 13, r109 13, r108 13, r107 13 (by decide) (by decide), r106 13, g13]),
    (by rw [r111 5, r110 5, r109 5, r108 5, r107 5 (by decide) (by decide), r106 5, g5]),
    (by rw [r111 3, r110 3, r109 3, r108 3, r107 3 (by decide) (by decide), r106 3, g3]),
    (by rw [r111 6, r110 6, r109 6, r108 6, r107 6 (by decide) (by decide), r106 6, g6])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
