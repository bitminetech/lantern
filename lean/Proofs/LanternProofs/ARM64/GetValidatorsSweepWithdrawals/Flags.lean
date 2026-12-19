import LanternProofs.ValidatorSweepBytes
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Branches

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

theorem needLt (a : Args) : need a < 2^64 := by unfold need;cases a.preset <;> decide
theorem limitLt (a : Args) : limit a < 2^64 := by have := params a;omega
theorem sizeLt (a : Args) : listBytes a.preset < 2^64 := by have := params a;omega


theorem cmpConstant (ha : admitted e m a) (h : Ready e i s) (hi : i < 175)
    (x : Nat) (y : BitVec 12) (code : inst a i = .addSubImm .W64 .SUBS .xzr (r x) y false) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i] ∧
      t.pstate = (AddWithCarry64 (get s x) (~~~(y.zeroExtend 64)) true).2 ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let v := s.setPState (AddWithCarry64 (get s x) (~~~(y.zeroExtend 64)) true).2
  refine ⟨v.advancePC,⟨?_,h.running,h.sp,h.saved,h.stable⟩,
    one ha h hi code rfl rfl ?_ [] ?_,rfl,rfl,fun _ => rfl⟩
  · exact forward (s := v) h.pc
  · rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

theorem above (x y : BitVec 64) :
    (ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = true) = (y.toNat < x.toNat) := by
  simp [ConditionHolds,subC,subZ]
  bv_omega

theorem readOut (ha : admitted e m a) (h : Ready e i s) (o : Output a p 8) :
    s.mem.canRead (addr p) 8 = true :=
  canRead8_of_canRead1 _ _ fun _ hj => h.stable.read (ha.2.writePerm _ (o.wr _ (ForkDataRoot.byteIn o.fit hj))).1


end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
