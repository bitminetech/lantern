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

def paLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 41 (rd (cursor a j+64) 8),
    ev e 42,
    ev e 43,
    ev e 44]


theorem runPA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e 41 s)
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
    (g3 : get s 3 = addr (cursor a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e (if 2^64 ≤ sum.toNat+w.amount.toNat then 148 else 45) t ∧
      Segment e s t (paLog e a j) ∧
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
      get t 1 = addr (sum.toNat+w.amount.toNat) ∧
      get t 3 = addr (cursor a j) ∧
      get t 6 = addr (n+1) := by
  let s41 := s
  have h41 : Ready e 41 s41 := h
  have b41 : s41.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  obtain ⟨s42,h42,p41,x41,r41,m41⟩ := readAt ha h41 (by decide) 8 3 64 (by decide) rfl
    (inRead ha h41 (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).fit (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).rd)
    (by rw [g3];exact (BitVec.ofNat_add (cursor a j) 64).symm) (w.amount.toNat) (by rw [b41];exact (read.read he (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).toInput).trans ahead.2.2)
  have b42 : s42.mem.read8 = s.mem.read8 := by rw [m41]
  have cpu42 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) s42 = (put s42 1 (addr (sum.toNat+w.amount.toNat))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 1) (r 8)) s42 = _
    rw [addRegStep,r41 1 (by decide) (by decide),g1,x41]
    exact congrArg (fun w => (put s42 1 w).advancePC) ((BitVec.ofNat_add (sum.toNat) (w.amount.toNat)).symm)
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := register ha h42 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu42 [] (Event.mk.injEq .. |>.mpr ⟨h42.pc,h42.sp,rfl,rfl⟩)
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42];exact b42
  obtain ⟨s44,h44,p43,flags43,m43,r43⟩ := compareStep ha h43 (by decide) 1 8 rfl
  have b44 : s44.mem.read8 = s.mem.read8 := by rw [m43];exact b43
  obtain ⟨s45,h45,p44,m44,r44⟩ := branch ha h44 (by decide) (j:=148) .CC 416
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ sum.toNat+w.amount.toNat)
    (by rw [flags43,subZero,x42,r42 8 (by decide) (by decide),x41];exact carry _ _)
  have b45 : s45.mem.read8 = s.mem.read8 := by rw [m44];exact b44
  exact ⟨_,
    h45,
    (((p41.join p42).join p43).join p44),
    b45,
    (by rw [r44 0, r43 0, r42 0 (by decide) (by decide), r41 0 (by decide) (by decide), g0]),
    (by rw [r44 2, r43 2, r42 2 (by decide) (by decide), r41 2 (by decide) (by decide), g2]),
    (by rw [r44 4, r43 4, r42 4 (by decide) (by decide), r41 4 (by decide) (by decide), g4]),
    (by rw [r44 11, r43 11, r42 11 (by decide) (by decide), r41 11 (by decide) (by decide), g11]),
    (by rw [r44 9, r43 9, r42 9 (by decide) (by decide), r41 9 (by decide) (by decide), g9]),
    (by rw [r44 10, r43 10, r42 10 (by decide) (by decide), r41 10 (by decide) (by decide), g10]),
    (by rw [r44 12, r43 12, r42 12 (by decide) (by decide), r41 12 (by decide) (by decide), g12]),
    (by rw [r44 13, r43 13, r42 13 (by decide) (by decide), r41 13 (by decide) (by decide), g13]),
    (by rw [r44 5, r43 5, r42 5 (by decide) (by decide), r41 5 (by decide) (by decide), g5]),
    (by rw [r44 7, r43 7, r42 7 (by decide) (by decide), r41 7 (by decide) (by decide), g7]),
    (by rw [r44 1, r43 1, x42]),
    (by rw [r44 3, r43 3, r42 3 (by decide) (by decide), r41 3 (by decide) (by decide), g3]),
    (by rw [r44 6, r43 6, r42 6 (by decide) (by decide), r41 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
