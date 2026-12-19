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

def exittestLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 75,
    ev e 76 (rd (field a+0) 8),
    ev e 77,
    ev e 78,
    ev e 79,
    ev e 80 (rd (source a idx+112) 8),
    ev e 81,
    ev e 82,
    ev e 83]


theorem runExitTest (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (safe : sum.toNat ≤ balance m a idx)
    (hi : idx < a.validators)
    (h : Ready e 75 s)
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
    (g8 : get s 8 = addr (balance m a idx)) :
    ∃ t, Ready e (if exitAt m a idx ≠ 2^64-1 then 155 else 84) t ∧
      Segment e s t (exittestLog e a idx) ∧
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
      get t 1 = addr ((net m a idx sum).toNat) ∧
      get t 3 = addr (source a idx) := by
  let s75 := s
  have h75 : Ready e 75 s75 := h
  have b75 : s75.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu75 : e.prog.evalInst (.addSubShift .W64 .SUB (r 1) (r 8) (r 1) .LSL 0) s75 = (put s75 1 (addr ((net m a idx sum).toNat))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 1) (r 8) (r 1)) s75 = _;rw [subRegStep,g8,g1,netWord safe]
  obtain ⟨s76,h76,p75,x75,r75,m75⟩ := register ha h75 (by decide)
    (op:=.addSubShift .W64 .SUB (r 1) (r 8) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu75 [] (Event.mk.injEq .. |>.mpr ⟨h75.pc,h75.sp,rfl,rfl⟩)
  have b76 : s76.mem.read8 = s.mem.read8 := by rw [m75]
  obtain ⟨s77,h77,p76,x76,r76,m76⟩ := readAt ha h76 (by decide) 3 9 0 (by decide) rfl
    (inRead ha h76 (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).rd)
    (by rw [r75 9 (by decide) (by decide),g9];exact BitVec.add_zero _) (a.offset) (by rw [b76];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off)
  have b77 : s77.mem.read8 = s.mem.read8 := by rw [m76];exact b76
  have cpu77 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) s77 = (put s77 3 (addr (base a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 0) (r 3)) s77 = _
    rw [addRegStep,r76 0 (by decide) (by decide),r75 0 (by decide) (by decide),g0,x76]
    exact congrArg (fun w => (put s77 3 w).advancePC) ((BitVec.ofNat_add (a.state) (a.offset)).symm)
  obtain ⟨s78,h78,p77,x77,r77,m77⟩ := register ha h77 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu77 [] (Event.mk.injEq .. |>.mpr ⟨h77.pc,h77.sp,rfl,rfl⟩)
  have b78 : s78.mem.read8 = s.mem.read8 := by rw [m77];exact b77
  have cpu78 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 7) 57 56) s78 = (put s78 8 (addr (idx*128))).advancePC := by
    change (put s78 8 (get s78 7 <<< (7:Nat))).advancePC = _
    rw [r77 7 (by decide) (by decide),r76 7 (by decide) (by decide),r75 7 (by decide) (by decide),g7,leftShift]
  obtain ⟨s79,h79,p78,x78,r78,m78⟩ := register ha h78 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 7) 57 56) rfl rfl rfl 8 (by decide) _ cpu78 [] (Event.mk.injEq .. |>.mpr ⟨h78.pc,h78.sp,rfl,rfl⟩)
  have b79 : s79.mem.read8 = s.mem.read8 := by rw [m78];exact b78
  have cpu79 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) s79 = (put s79 3 (addr (source a idx))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 3) (r 8)) s79 = _
    rw [addRegStep,r78 3 (by decide) (by decide),x77,x78]
    exact congrArg (fun w => (put s79 3 w).advancePC) ((BitVec.ofNat_add (base a) (idx*128)).symm)
  obtain ⟨s80,h80,p79,x79,r79,m79⟩ := register ha h79 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu79 [] (Event.mk.injEq .. |>.mpr ⟨h79.pc,h79.sp,rfl,rfl⟩)
  have b80 : s80.mem.read8 = s.mem.read8 := by rw [m79];exact b79
  obtain ⟨s81,h81,p80,x80,r80,m80⟩ := readAt ha h80 (by decide) 8 3 112 (by decide) rfl
    (inRead ha h80 (itemAligned he hi (off:=112) (by decide) (by decide)).fit (itemAligned he hi (off:=112) (by decide) (by decide)).rd)
    (by rw [x79];exact (BitVec.ofNat_add (source a idx) 112).symm) (exitAt m a idx) (by rw [b80];exact (read.read he (itemAligned he hi (off:=112) (by decide) (by decide)).toInput).trans rfl)
  have b81 : s81.mem.read8 = s.mem.read8 := by rw [m80];exact b80
  have cpu81 : e.prog.evalInst (.moveWide .W64 .MOVN (r 6) 0 0) s81 = (put s81 6 (addr (2^64-1))).advancePC := by
    rfl
  obtain ⟨s82,h82,p81,x81,r81,m81⟩ := register ha h81 (by decide)
    (op:=.moveWide .W64 .MOVN (r 6) 0 0) rfl rfl rfl 6 (by decide) _ cpu81 [] (Event.mk.injEq .. |>.mpr ⟨h81.pc,h81.sp,rfl,rfl⟩)
  have b82 : s82.mem.read8 = s.mem.read8 := by rw [m81];exact b81
  obtain ⟨s83,h83,p82,flags82,m82,r82⟩ := compareStep ha h82 (by decide) 8 6 rfl
  have b83 : s83.mem.read8 = s.mem.read8 := by rw [m82];exact b82
  obtain ⟨s84,h84,p83,m83,r83⟩ := branch ha h83 (by decide) (j:=155) .NE 288
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (exitAt m a idx ≠ 2^64-1)
    (by rw [flags82,r81 8 (by decide) (by decide),x80,x81];simp only [ConditionHolds,subZ];exact notEq (GetIndexForNewBuilder.u64At_lt _ _) (by decide : 2^64-1 < 2^64))
  have b84 : s84.mem.read8 = s.mem.read8 := by rw [m83];exact b83
  exact ⟨_,
    h84,
    ((((((((p75.join p76).join p77).join p78).join p79).join p80).join p81).join p82).join p83),
    b84,
    (by rw [r83 0, r82 0, r81 0 (by decide) (by decide), r80 0 (by decide) (by decide), r79 0 (by decide) (by decide), r78 0 (by decide) (by decide), r77 0 (by decide) (by decide), r76 0 (by decide) (by decide), r75 0 (by decide) (by decide), g0]),
    (by rw [r83 2, r82 2, r81 2 (by decide) (by decide), r80 2 (by decide) (by decide), r79 2 (by decide) (by decide), r78 2 (by decide) (by decide), r77 2 (by decide) (by decide), r76 2 (by decide) (by decide), r75 2 (by decide) (by decide), g2]),
    (by rw [r83 4, r82 4, r81 4 (by decide) (by decide), r80 4 (by decide) (by decide), r79 4 (by decide) (by decide), r78 4 (by decide) (by decide), r77 4 (by decide) (by decide), r76 4 (by decide) (by decide), r75 4 (by decide) (by decide), g4]),
    (by rw [r83 11, r82 11, r81 11 (by decide) (by decide), r80 11 (by decide) (by decide), r79 11 (by decide) (by decide), r78 11 (by decide) (by decide), r77 11 (by decide) (by decide), r76 11 (by decide) (by decide), r75 11 (by decide) (by decide), g11]),
    (by rw [r83 9, r82 9, r81 9 (by decide) (by decide), r80 9 (by decide) (by decide), r79 9 (by decide) (by decide), r78 9 (by decide) (by decide), r77 9 (by decide) (by decide), r76 9 (by decide) (by decide), r75 9 (by decide) (by decide), g9]),
    (by rw [r83 10, r82 10, r81 10 (by decide) (by decide), r80 10 (by decide) (by decide), r79 10 (by decide) (by decide), r78 10 (by decide) (by decide), r77 10 (by decide) (by decide), r76 10 (by decide) (by decide), r75 10 (by decide) (by decide), g10]),
    (by rw [r83 12, r82 12, r81 12 (by decide) (by decide), r80 12 (by decide) (by decide), r79 12 (by decide) (by decide), r78 12 (by decide) (by decide), r77 12 (by decide) (by decide), r76 12 (by decide) (by decide), r75 12 (by decide) (by decide), g12]),
    (by rw [r83 13, r82 13, r81 13 (by decide) (by decide), r80 13 (by decide) (by decide), r79 13 (by decide) (by decide), r78 13 (by decide) (by decide), r77 13 (by decide) (by decide), r76 13 (by decide) (by decide), r75 13 (by decide) (by decide), g13]),
    (by rw [r83 5, r82 5, r81 5 (by decide) (by decide), r80 5 (by decide) (by decide), r79 5 (by decide) (by decide), r78 5 (by decide) (by decide), r77 5 (by decide) (by decide), r76 5 (by decide) (by decide), r75 5 (by decide) (by decide), g5]),
    (by rw [r83 7, r82 7, r81 7 (by decide) (by decide), r80 7 (by decide) (by decide), r79 7 (by decide) (by decide), r78 7 (by decide) (by decide), r77 7 (by decide) (by decide), r76 7 (by decide) (by decide), r75 7 (by decide) (by decide), g7]),
    (by rw [r83 1, r82 1, r81 1 (by decide) (by decide), r80 1 (by decide) (by decide), r79 1 (by decide) (by decide), r78 1 (by decide) (by decide), r77 1 (by decide) (by decide), r76 1 (by decide) (by decide), x75]),
    (by rw [r83 3, r82 3, r81 3 (by decide) (by decide), r80 3 (by decide) (by decide), x79])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
