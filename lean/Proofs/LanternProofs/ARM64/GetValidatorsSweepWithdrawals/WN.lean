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

def wnLog (e : Env) (_a : Args) : List Event := [
    ev e 61,
    ev e 62,
    ev e 63]


theorem runWN (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 61 s)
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
    (g1 : get s 1 = addr (sum.toNat))
    (g3 : get s 3 = addr (dest a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e 53 t ∧
      Segment e s t (wnLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (dest a (j+1)) ∧
      get t 6 = addr (n) := by
  let s61 := s
  have h61 : Ready e 61 s61 := h
  have b61 : s61.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu61 : e.prog.evalInst (immOp .ADD 3 3 0x30) s61 = (put s61 3 (addr (dest a (j+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g3];exact congrArg (fun w => (put s61 3 w).advancePC) (newCursor a.out j)
  obtain ⟨s62,h62,p61,x61,r61,m61⟩ := register ha h61 (by decide)
    (op:=immOp .ADD 3 3 0x30) rfl rfl rfl 3 (by decide) _ cpu61 [] (Event.mk.injEq .. |>.mpr ⟨h61.pc,h61.sp,rfl,rfl⟩)
  have b62 : s62.mem.read8 = s.mem.read8 := by rw [m61]
  have cpu62 : e.prog.evalInst (immOp .SUB 6 6 0x1) s62 = (put s62 6 (addr (n))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 6 6 1) s62 = (put s62 6 (get s62 6 - 1)).advancePC := by
      change (put s62 6 (AddWithCarry64 (get s62 6) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r61 6 (by decide) (by decide),g6,AddBuilderToRegistry.decOne]
  obtain ⟨s63,h63,p62,x62,r62,m62⟩ := register ha h62 (by decide)
    (op:=immOp .SUB 6 6 0x1) rfl rfl rfl 6 (by decide) _ cpu62 [] (Event.mk.injEq .. |>.mpr ⟨h62.pc,h62.sp,rfl,rfl⟩)
  have b63 : s63.mem.read8 = s.mem.read8 := by rw [m62];exact b62
  obtain ⟨s64,h64,p63,m63,r63⟩ := back63 ha h63
  have b64 : s64.mem.read8 = s.mem.read8 := by rw [m63];exact b63
  exact ⟨_,
    h64,
    ((p61.join p62).join p63),
    b64,
    (by rw [r63 0, r62 0 (by decide) (by decide), r61 0 (by decide) (by decide), g0]),
    (by rw [r63 2, r62 2 (by decide) (by decide), r61 2 (by decide) (by decide), g2]),
    (by rw [r63 4, r62 4 (by decide) (by decide), r61 4 (by decide) (by decide), g4]),
    (by rw [r63 11, r62 11 (by decide) (by decide), r61 11 (by decide) (by decide), g11]),
    (by rw [r63 9, r62 9 (by decide) (by decide), r61 9 (by decide) (by decide), g9]),
    (by rw [r63 10, r62 10 (by decide) (by decide), r61 10 (by decide) (by decide), g10]),
    (by rw [r63 12, r62 12 (by decide) (by decide), r61 12 (by decide) (by decide), g12]),
    (by rw [r63 13, r62 13 (by decide) (by decide), r61 13 (by decide) (by decide), g13]),
    (by rw [r63 5, r62 5 (by decide) (by decide), r61 5 (by decide) (by decide), g5]),
    (by rw [r63 7, r62 7 (by decide) (by decide), r61 7 (by decide) (by decide), g7]),
    (by rw [r63 1, r62 1 (by decide) (by decide), r61 1 (by decide) (by decide), g1]),
    (by rw [r63 3, r62 3 (by decide) (by decide), x61]),
    (by rw [r63 6, x62])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
