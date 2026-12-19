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

def cycleLog (e : Env) (_a : Args) : List Event := [
    ev e 132,
    ev e 133,
    ev e 134]


theorem runCycle (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.builders)
    (h : Ready e 132 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e (if idx+1 < a.builders then 136 else 135) t ∧
      Segment e s t (cycleLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx+1) := by
  let s132 := s
  have h132 : Ready e 132 s132 := h
  have b132 : s132.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu132 : e.prog.evalInst (immOp .ADD 5 5 0x1) s132 = (put s132 5 (addr (idx+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g5];exact congrArg (fun w => (put s132 5 w).advancePC) (BitVec.ofNat_add idx 1).symm
  obtain ⟨s133,h133,p132,x132,r132,m132⟩ := register ha h132 (by decide)
    (op:=immOp .ADD 5 5 0x1) rfl rfl rfl 5 (by decide) _ cpu132 [] (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  have b133 : s133.mem.read8 = s.mem.read8 := by rw [m132]
  obtain ⟨s134,h134,p133,flags133,m133,r133⟩ := compareStep ha h133 (by decide) 5 10 rfl
  have b134 : s134.mem.read8 = s.mem.read8 := by rw [m133];exact b133
  obtain ⟨s135,h135,p134,m134,r134⟩ := branch ha h134 (by decide) (j:=136) .CC 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (idx+1 < a.builders)
    (by rw [flags133,subZero,x132,addrVal (show idx+1 < 2^64 from Nat.lt_of_le_of_lt hi he.buildersLt),r132 10 (by decide) (by decide),g10,addrVal he.buildersLt])
  have b135 : s135.mem.read8 = s.mem.read8 := by rw [m134];exact b134
  exact ⟨_,
    h135,
    ((p132.join p133).join p134),
    b135,
    (by rw [r134 0, r133 0, r132 0 (by decide) (by decide), g0]),
    (by rw [r134 2, r133 2, r132 2 (by decide) (by decide), g2]),
    (by rw [r134 4, r133 4, r132 4 (by decide) (by decide), g4]),
    (by rw [r134 11, r133 11, r132 11 (by decide) (by decide), g11]),
    (by rw [r134 9, r133 9, r132 9 (by decide) (by decide), g9]),
    (by rw [r134 10, r133 10, r132 10 (by decide) (by decide), g10]),
    (by rw [r134 12, r133 12, r132 12 (by decide) (by decide), g12]),
    (by rw [r134 13, r133 13, r132 13 (by decide) (by decide), g13]),
    (by rw [r134 5, r133 5, x132])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
