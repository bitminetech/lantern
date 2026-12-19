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

def waLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 54 (rd (dest a j+80) 8),
    ev e 55,
    ev e 56,
    ev e 57]


theorem runWA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e 54 s)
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
    ∃ t, Ready e (if 2^64 ≤ sum.toNat+w.amount.toNat then 148 else 58) t ∧
      Segment e s t (waLog e a j) ∧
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
      get t 3 = addr (dest a j) ∧
      get t 6 = addr (n+1) := by
  let s54 := s
  have h54 : Ready e 54 s54 := h
  have b54 : s54.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  obtain ⟨s55,h55,p54,x54,r54,m54⟩ := readAt ha h54 (by decide) 8 3 80 (by decide) rfl
    (readOut ha h54 (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)))
    (by rw [g3];exact (BitVec.ofNat_add (dest a j) 80).symm) (w.amount.toNat) (by rw [b54];exact ahead.2.2)
  have b55 : s55.mem.read8 = s.mem.read8 := by rw [m54]
  have cpu55 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) s55 = (put s55 1 (addr (sum.toNat+w.amount.toNat))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 1) (r 8)) s55 = _
    rw [addRegStep,r54 1 (by decide) (by decide),g1,x54]
    exact congrArg (fun w => (put s55 1 w).advancePC) ((BitVec.ofNat_add (sum.toNat) (w.amount.toNat)).symm)
  obtain ⟨s56,h56,p55,x55,r55,m55⟩ := register ha h55 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu55 [] (Event.mk.injEq .. |>.mpr ⟨h55.pc,h55.sp,rfl,rfl⟩)
  have b56 : s56.mem.read8 = s.mem.read8 := by rw [m55];exact b55
  obtain ⟨s57,h57,p56,flags56,m56,r56⟩ := compareStep ha h56 (by decide) 1 8 rfl
  have b57 : s57.mem.read8 = s.mem.read8 := by rw [m56];exact b56
  obtain ⟨s58,h58,p57,m57,r57⟩ := branch ha h57 (by decide) (j:=148) .CC 364
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ sum.toNat+w.amount.toNat)
    (by rw [flags56,subZero,x55,r55 8 (by decide) (by decide),x54];exact carry _ _)
  have b58 : s58.mem.read8 = s.mem.read8 := by rw [m57];exact b57
  exact ⟨_,
    h58,
    (((p54.join p55).join p56).join p57),
    b58,
    (by rw [r57 0, r56 0, r55 0 (by decide) (by decide), r54 0 (by decide) (by decide), g0]),
    (by rw [r57 2, r56 2, r55 2 (by decide) (by decide), r54 2 (by decide) (by decide), g2]),
    (by rw [r57 4, r56 4, r55 4 (by decide) (by decide), r54 4 (by decide) (by decide), g4]),
    (by rw [r57 11, r56 11, r55 11 (by decide) (by decide), r54 11 (by decide) (by decide), g11]),
    (by rw [r57 9, r56 9, r55 9 (by decide) (by decide), r54 9 (by decide) (by decide), g9]),
    (by rw [r57 10, r56 10, r55 10 (by decide) (by decide), r54 10 (by decide) (by decide), g10]),
    (by rw [r57 12, r56 12, r55 12 (by decide) (by decide), r54 12 (by decide) (by decide), g12]),
    (by rw [r57 13, r56 13, r55 13 (by decide) (by decide), r54 13 (by decide) (by decide), g13]),
    (by rw [r57 5, r56 5, r55 5 (by decide) (by decide), r54 5 (by decide) (by decide), g5]),
    (by rw [r57 7, r56 7, r55 7 (by decide) (by decide), r54 7 (by decide) (by decide), g7]),
    (by rw [r57 1, r56 1, x55]),
    (by rw [r57 3, r56 3, r55 3 (by decide) (by decide), r54 3 (by decide) (by decide), g3]),
    (by rw [r57 6, r56 6, r55 6 (by decide) (by decide), r54 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
