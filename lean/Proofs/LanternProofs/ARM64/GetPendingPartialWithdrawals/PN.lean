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

def pnLog (e : Env) (_a : Args) : List Event := [
    ev e 52,
    ev e 53,
    ev e 54]


theorem runPN (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 52 s)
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
    (g3 : get s 3 = addr (cursor a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e 44 t ∧
      Segment e s t (pnLog e a) ∧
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
      get t 3 = addr (cursor a (j+1)) ∧
      get t 6 = addr (n) := by
  let s52 := s
  have h52 : Ready e 52 s52 := h
  have b52 : s52.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu52 : e.prog.evalInst (immOp .ADD 3 3 0x30) s52 = (put s52 3 (addr (cursor a (j+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g3];exact congrArg (fun w => (put s52 3 w).advancePC) (newCursor a.prior j)
  obtain ⟨s53,h53,p52,x52,r52,m52⟩ := register ha h52 (by decide)
    (op:=immOp .ADD 3 3 0x30) rfl rfl rfl 3 (by decide) _ cpu52 [] (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have b53 : s53.mem.read8 = s.mem.read8 := by rw [m52]
  have cpu53 : e.prog.evalInst (immOp .SUB 6 6 0x1) s53 = (put s53 6 (addr (n))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 6 6 1) s53 = (put s53 6 (get s53 6 - 1)).advancePC := by
      change (put s53 6 (AddWithCarry64 (get s53 6) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r52 6 (by decide) (by decide),g6,AddBuilderToRegistry.decOne]
  obtain ⟨s54,h54,p53,x53,r53,m53⟩ := register ha h53 (by decide)
    (op:=immOp .SUB 6 6 0x1) rfl rfl rfl 6 (by decide) _ cpu53 [] (Event.mk.injEq .. |>.mpr ⟨h53.pc,h53.sp,rfl,rfl⟩)
  have b54 : s54.mem.read8 = s.mem.read8 := by rw [m53];exact b53
  obtain ⟨s55,h55,p54,m54,r54⟩ := back54 ha h54
  have b55 : s55.mem.read8 = s.mem.read8 := by rw [m54];exact b54
  exact ⟨_,
    h55,
    ((p52.join p53).join p54),
    b55,
    (by rw [r54 0, r53 0 (by decide) (by decide), r52 0 (by decide) (by decide), g0]),
    (by rw [r54 2, r53 2 (by decide) (by decide), r52 2 (by decide) (by decide), g2]),
    (by rw [r54 4, r53 4 (by decide) (by decide), r52 4 (by decide) (by decide), g4]),
    (by rw [r54 11, r53 11 (by decide) (by decide), r52 11 (by decide) (by decide), g11]),
    (by rw [r54 9, r53 9 (by decide) (by decide), r52 9 (by decide) (by decide), g9]),
    (by rw [r54 10, r53 10 (by decide) (by decide), r52 10 (by decide) (by decide), g10]),
    (by rw [r54 12, r53 12 (by decide) (by decide), r52 12 (by decide) (by decide), g12]),
    (by rw [r54 13, r53 13 (by decide) (by decide), r52 13 (by decide) (by decide), g13]),
    (by rw [r54 5, r53 5 (by decide) (by decide), r52 5 (by decide) (by decide), g5]),
    (by rw [r54 7, r53 7 (by decide) (by decide), r52 7 (by decide) (by decide), g7]),
    (by rw [r54 1, r53 1 (by decide) (by decide), r52 1 (by decide) (by decide), g1]),
    (by rw [r54 3, r53 3 (by decide) (by decide), x52]),
    (by rw [r54 6, x53])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
