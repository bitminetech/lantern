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

def bumpLog (e : Env) (a : Args) : List Event := [
    ev e 152 (rd (a.out+32) 8),
    ev e 153,
    ev e 154 (wr (a.out+32) 8)]


theorem runBump (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (count : u64At s.mem.read8 (a.out+32) = pos)
    (h : Ready e 152 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k)) :
    ∃ t, Ready e 155 t ∧
      Segment e s t (bumpLog e a) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read8 t.mem.read8 (a.out+32) 8 (pos+1) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) := by
  let s152 := s
  have h152 : Ready e 152 s152 := h
  have b152 : s152.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s153,h153,p152,x152,r152,m152⟩ := readAt ha h152 (by decide) 8 4 32 (by decide) rfl
    (readOut ha h152 (outSpan he (off:=32) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 32).symm) (pos) (by rw [b152];exact count)
  have b153 : s153.mem.read8 = s.mem.read8 := by rw [m152]
  have cpu153 : e.prog.evalInst (immOp .ADD 8 8 0x1) s153 = (put s153 8 (addr (pos+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x152];exact congrArg (fun w => (put s153 8 w).advancePC) (BitVec.ofNat_add pos 1).symm
  obtain ⟨s154,h154,p153,x153,r153,m153⟩ := register ha h153 (by decide)
    (op:=immOp .ADD 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu153 [] (Event.mk.injEq .. |>.mpr ⟨h153.pc,h153.sp,rfl,rfl⟩)
  have b154 : s154.mem.read8 = s.mem.read8 := by rw [m153];exact b153
  obtain ⟨s155,h155,p154,wr154,r154⟩ := publish ha h154 (by decide)
    (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr 8 4 32 rfl
    (by rw [r153 4 (by decide) (by decide),r152 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 32).symm) (v:=pos+1) (by have := params a;omega) x153
  rw [b154] at wr154
  have b155 := wr154
  exact ⟨_,
    h155,
    ((p152.join p153).join p154),
    b155,
    (by rw [r154 0, r153 0 (by decide) (by decide), r152 0 (by decide) (by decide), g0]),
    (by rw [r154 2, r153 2 (by decide) (by decide), r152 2 (by decide) (by decide), g2]),
    (by rw [r154 4, r153 4 (by decide) (by decide), r152 4 (by decide) (by decide), g4]),
    (by rw [r154 11, r153 11 (by decide) (by decide), r152 11 (by decide) (by decide), g11]),
    (by rw [r154 9, r153 9 (by decide) (by decide), r152 9 (by decide) (by decide), g9]),
    (by rw [r154 10, r153 10 (by decide) (by decide), r152 10 (by decide) (by decide), g10]),
    (by rw [r154 12, r153 12 (by decide) (by decide), r152 12 (by decide) (by decide), g12]),
    (by rw [r154 13, r153 13 (by decide) (by decide), r152 13 (by decide) (by decide), g13]),
    (by rw [r154 5, r153 5 (by decide) (by decide), r152 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
