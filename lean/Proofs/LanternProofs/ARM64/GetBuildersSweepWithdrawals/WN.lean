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

def wnLog (e : Env) (_a : Args) : List Event := [
    ev e 58,
    ev e 59,
    ev e 60]


theorem runWN (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 58 s)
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
    (g1 : get s 1 = addr (sum.toNat))
    (g3 : get s 3 = addr (dest a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e 50 t ∧
      Segment e s t (wnLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (dest a (j+1)) ∧
      get t 6 = addr (n) := by
  let s58 := s
  have h58 : Ready e 58 s58 := h
  have b58 : s58.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu58 : e.prog.evalInst (immOp .ADD 3 3 0x30) s58 = (put s58 3 (addr (dest a (j+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g3];exact congrArg (fun w => (put s58 3 w).advancePC) (newCursor a.out j)
  obtain ⟨s59,h59,p58,x58,r58,m58⟩ := register ha h58 (by decide)
    (op:=immOp .ADD 3 3 0x30) rfl rfl rfl 3 (by decide) _ cpu58 [] (Event.mk.injEq .. |>.mpr ⟨h58.pc,h58.sp,rfl,rfl⟩)
  have b59 : s59.mem.read8 = s.mem.read8 := by rw [m58]
  have cpu59 : e.prog.evalInst (immOp .SUB 6 6 0x1) s59 = (put s59 6 (addr (n))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 6 6 1) s59 = (put s59 6 (get s59 6 - 1)).advancePC := by
      change (put s59 6 (AddWithCarry64 (get s59 6) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r58 6 (by decide) (by decide),g6,AddBuilderToRegistry.decOne]
  obtain ⟨s60,h60,p59,x59,r59,m59⟩ := register ha h59 (by decide)
    (op:=immOp .SUB 6 6 0x1) rfl rfl rfl 6 (by decide) _ cpu59 [] (Event.mk.injEq .. |>.mpr ⟨h59.pc,h59.sp,rfl,rfl⟩)
  have b60 : s60.mem.read8 = s.mem.read8 := by rw [m59];exact b59
  obtain ⟨s61,h61,p60,m60,r60⟩ := back60 ha h60
  have b61 : s61.mem.read8 = s.mem.read8 := by rw [m60];exact b60
  exact ⟨_,
    h61,
    ((p58.join p59).join p60),
    b61,
    (by rw [r60 0, r59 0 (by decide) (by decide), r58 0 (by decide) (by decide), g0]),
    (by rw [r60 2, r59 2 (by decide) (by decide), r58 2 (by decide) (by decide), g2]),
    (by rw [r60 4, r59 4 (by decide) (by decide), r58 4 (by decide) (by decide), g4]),
    (by rw [r60 11, r59 11 (by decide) (by decide), r58 11 (by decide) (by decide), g11]),
    (by rw [r60 9, r59 9 (by decide) (by decide), r58 9 (by decide) (by decide), g9]),
    (by rw [r60 10, r59 10 (by decide) (by decide), r58 10 (by decide) (by decide), g10]),
    (by rw [r60 12, r59 12 (by decide) (by decide), r58 12 (by decide) (by decide), g12]),
    (by rw [r60 13, r59 13 (by decide) (by decide), r58 13 (by decide) (by decide), g13]),
    (by rw [r60 5, r59 5 (by decide) (by decide), r58 5 (by decide) (by decide), g5]),
    (by rw [r60 7, r59 7 (by decide) (by decide), r58 7 (by decide) (by decide), g7]),
    (by rw [r60 1, r59 1 (by decide) (by decide), r58 1 (by decide) (by decide), g1]),
    (by rw [r60 3, r59 3 (by decide) (by decide), x58]),
    (by rw [r60 6, x59])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
