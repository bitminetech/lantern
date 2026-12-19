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

def wnLog (e : Env) (_a : Args) : List Event := [
    ev e 65,
    ev e 66,
    ev e 67]


theorem runWN (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 65 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g7 : get s 7 = addr (idx))
    (g1 : get s 1 = addr (sum.toNat))
    (g3 : get s 3 = addr (dest a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e 57 t ∧
      Segment e s t (wnLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) ∧
      get t 7 = addr (idx) ∧
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (dest a (j+1)) ∧
      get t 6 = addr (n) := by
  let s65 := s
  have h65 : Ready e 65 s65 := h
  have b65 : s65.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu65 : e.prog.evalInst (immOp .ADD 3 3 0x30) s65 = (put s65 3 (addr (dest a (j+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g3];exact congrArg (fun w => (put s65 3 w).advancePC) (newCursor a.out j)
  obtain ⟨s66,h66,p65,x65,r65,m65⟩ := register ha h65 (by decide)
    (op:=immOp .ADD 3 3 0x30) rfl rfl rfl 3 (by decide) _ cpu65 [] (Event.mk.injEq .. |>.mpr ⟨h65.pc,h65.sp,rfl,rfl⟩)
  have b66 : s66.mem.read8 = s.mem.read8 := by rw [m65]
  have cpu66 : e.prog.evalInst (immOp .SUB 6 6 0x1) s66 = (put s66 6 (addr (n))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 6 6 1) s66 = (put s66 6 (get s66 6 - 1)).advancePC := by
      change (put s66 6 (AddWithCarry64 (get s66 6) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r65 6 (by decide) (by decide),g6,AddBuilderToRegistry.decOne]
  obtain ⟨s67,h67,p66,x66,r66,m66⟩ := register ha h66 (by decide)
    (op:=immOp .SUB 6 6 0x1) rfl rfl rfl 6 (by decide) _ cpu66 [] (Event.mk.injEq .. |>.mpr ⟨h66.pc,h66.sp,rfl,rfl⟩)
  have b67 : s67.mem.read8 = s.mem.read8 := by rw [m66];exact b66
  obtain ⟨s68,h68,p67,m67,r67⟩ := back67 ha h67
  have b68 : s68.mem.read8 = s.mem.read8 := by rw [m67];exact b67
  exact ⟨_,
    h68,
    ((p65.join p66).join p67),
    b68,
    (by rw [r67 0, r66 0 (by decide) (by decide), r65 0 (by decide) (by decide), g0]),
    (by rw [r67 2, r66 2 (by decide) (by decide), r65 2 (by decide) (by decide), g2]),
    (by rw [r67 4, r66 4 (by decide) (by decide), r65 4 (by decide) (by decide), g4]),
    (by rw [r67 11, r66 11 (by decide) (by decide), r65 11 (by decide) (by decide), g11]),
    (by rw [r67 9, r66 9 (by decide) (by decide), r65 9 (by decide) (by decide), g9]),
    (by rw [r67 10, r66 10 (by decide) (by decide), r65 10 (by decide) (by decide), g10]),
    (by rw [r67 12, r66 12 (by decide) (by decide), r65 12 (by decide) (by decide), g12]),
    (by rw [r67 13, r66 13 (by decide) (by decide), r65 13 (by decide) (by decide), g13]),
    (by rw [r67 5, r66 5 (by decide) (by decide), r65 5 (by decide) (by decide), g5]),
    (by rw [r67 7, r66 7 (by decide) (by decide), r65 7 (by decide) (by decide), g7]),
    (by rw [r67 1, r66 1 (by decide) (by decide), r65 1 (by decide) (by decide), g1]),
    (by rw [r67 3, r66 3 (by decide) (by decide), x65]),
    (by rw [r67 6, x66])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
