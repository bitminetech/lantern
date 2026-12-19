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

def bumpLog (e : Env) (a : Args) : List Event := [
    ev e 154 (rd (a.out+32) 8),
    ev e 155,
    ev e 156 (wr (a.out+32) 8)]


theorem runBump (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (count : u64At s.mem.read8 (a.out+32) = pos)
    (h : Ready e 154 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e 157 t ∧
      Segment e s t (bumpLog e a) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read8 t.mem.read8 (a.out+32) 8 (pos+1) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) := by
  let s154 := s
  have h154 : Ready e 154 s154 := h
  have b154 : s154.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s155,h155,p154,x154,r154,m154⟩ := readAt ha h154 (by decide) 8 4 32 (by decide) rfl
    (readOut ha h154 (outSpan he (off:=32) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 32).symm) (pos) (by rw [b154];exact count)
  have b155 : s155.mem.read8 = s.mem.read8 := by rw [m154]
  have cpu155 : e.prog.evalInst (immOp .ADD 8 8 0x1) s155 = (put s155 8 (addr (pos+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x154];exact congrArg (fun w => (put s155 8 w).advancePC) (BitVec.ofNat_add pos 1).symm
  obtain ⟨s156,h156,p155,x155,r155,m155⟩ := register ha h155 (by decide)
    (op:=immOp .ADD 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu155 [] (Event.mk.injEq .. |>.mpr ⟨h155.pc,h155.sp,rfl,rfl⟩)
  have b156 : s156.mem.read8 = s.mem.read8 := by rw [m155];exact b155
  obtain ⟨s157,h157,p156,wr156,r156⟩ := publish ha h156 (by decide)
    (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr 8 4 32 rfl
    (by rw [r155 4 (by decide) (by decide),r154 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 32).symm) (v:=pos+1) (by have := params a;omega) x155
  rw [b156] at wr156
  have b157 := wr156
  exact ⟨_,
    h157,
    ((p154.join p155).join p156),
    b157,
    (by rw [r156 0, r155 0 (by decide) (by decide), r154 0 (by decide) (by decide), g0]),
    (by rw [r156 2, r155 2 (by decide) (by decide), r154 2 (by decide) (by decide), g2]),
    (by rw [r156 4, r155 4 (by decide) (by decide), r154 4 (by decide) (by decide), g4]),
    (by rw [r156 11, r155 11 (by decide) (by decide), r154 11 (by decide) (by decide), g11]),
    (by rw [r156 9, r155 9 (by decide) (by decide), r154 9 (by decide) (by decide), g9]),
    (by rw [r156 10, r155 10 (by decide) (by decide), r154 10 (by decide) (by decide), g10]),
    (by rw [r156 12, r155 12 (by decide) (by decide), r154 12 (by decide) (by decide), g12]),
    (by rw [r156 13, r155 13 (by decide) (by decide), r154 13 (by decide) (by decide), g13]),
    (by rw [r156 5, r155 5 (by decide) (by decide), r154 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
