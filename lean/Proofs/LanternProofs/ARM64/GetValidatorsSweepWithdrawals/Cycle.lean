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

def cycleLog (e : Env) (_a : Args) : List Event := [
    ev e 157,
    ev e 158,
    ev e 159]


theorem runCycle (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.validators)
    (h : Ready e 157 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e (if idx+1 < a.validators then 161 else 160) t ∧
      Segment e s t (cycleLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx+1) := by
  let s157 := s
  have h157 : Ready e 157 s157 := h
  have b157 : s157.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu157 : e.prog.evalInst (immOp .ADD 5 5 0x1) s157 = (put s157 5 (addr (idx+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g5];exact congrArg (fun w => (put s157 5 w).advancePC) (BitVec.ofNat_add idx 1).symm
  obtain ⟨s158,h158,p157,x157,r157,m157⟩ := register ha h157 (by decide)
    (op:=immOp .ADD 5 5 0x1) rfl rfl rfl 5 (by decide) _ cpu157 [] (Event.mk.injEq .. |>.mpr ⟨h157.pc,h157.sp,rfl,rfl⟩)
  have b158 : s158.mem.read8 = s.mem.read8 := by rw [m157]
  obtain ⟨s159,h159,p158,flags158,m158,r158⟩ := compareStep ha h158 (by decide) 5 10 rfl
  have b159 : s159.mem.read8 = s.mem.read8 := by rw [m158];exact b158
  obtain ⟨s160,h160,p159,m159,r159⟩ := branch ha h159 (by decide) (j:=161) .CC 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (idx+1 < a.validators)
    (by rw [flags158,subZero,x157,addrVal (show idx+1 < 2^64 from Nat.lt_of_le_of_lt hi he.validatorsLt),r157 10 (by decide) (by decide),g10,addrVal he.validatorsLt])
  have b160 : s160.mem.read8 = s.mem.read8 := by rw [m159];exact b159
  exact ⟨_,
    h160,
    ((p157.join p158).join p159),
    b160,
    (by rw [r159 0, r158 0, r157 0 (by decide) (by decide), g0]),
    (by rw [r159 2, r158 2, r157 2 (by decide) (by decide), g2]),
    (by rw [r159 4, r158 4, r157 4 (by decide) (by decide), g4]),
    (by rw [r159 11, r158 11, r157 11 (by decide) (by decide), g11]),
    (by rw [r159 9, r158 9, r157 9 (by decide) (by decide), g9]),
    (by rw [r159 10, r158 10, r157 10 (by decide) (by decide), g10]),
    (by rw [r159 12, r158 12, r157 12 (by decide) (by decide), g12]),
    (by rw [r159 13, r158 13, r157 13 (by decide) (by decide), g13]),
    (by rw [r159 5, r158 5, x157])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
