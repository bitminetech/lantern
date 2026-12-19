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

def checkLog (e : Env) (a : Args) : List Event := [
    ev e 73,
    ev e 74 (rd (a.out+32) 8),
    ev e 75,
    ev e 76,
    ev e 77,
    ev e 78,
    ev e 79 (rd (a.out+0) 8),
    ev e 80,
    ev e 81,
    ev e 82]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hp : sum.toNat < balance m a idx)
    (h : Ready e 73 s)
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
    (g3 : get s 3 = addr (source a idx))
    (g8 : get s 8 = addr (balance m a idx)) :
    ∃ t, Ready e (if next.toNat = 2^64-1 then 148 else 83) t ∧
      Segment e s t (checkLog e a) ∧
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
      get t 1 = addr ((remaining m a idx sum).toNat) ∧
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (dest a ws.size) ∧
      get t 8 = addr (next.toNat) := by
  let s73 := s
  have h73 : Ready e 73 s73 := h
  have b73 : s73.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu73 : e.prog.evalInst (.addSubShift .W64 .SUB (r 1) (r 8) (r 1) .LSL 0) s73 = (put s73 1 (addr ((remaining m a idx sum).toNat))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 1) (r 8) (r 1)) s73 = _;rw [subRegStep,g8,g1,remWord hp]
  obtain ⟨s74,h74,p73,x73,r73,m73⟩ := register ha h73 (by decide)
    (op:=.addSubShift .W64 .SUB (r 1) (r 8) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu73 [] (Event.mk.injEq .. |>.mpr ⟨h73.pc,h73.sp,rfl,rfl⟩)
  have b74 : s74.mem.read8 = s.mem.read8 := by rw [m73]
  obtain ⟨s75,h75,p74,x74,r74,m74⟩ := readAt ha h74 (by decide) 8 4 32 (by decide) rfl
    (readOut ha h74 (outSpan he (off:=32) (by decide) (by decide)))
    (by rw [r73 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 32).symm) (ws.size) (by rw [b74];exact pub.count.2)
  have b75 : s75.mem.read8 = s.mem.read8 := by rw [m74];exact b74
  have cpu75 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 8) 60 59) s75 = (put s75 8 (addr (ws.size*16))).advancePC := by
    change (put s75 8 (get s75 8 <<< (4:Nat))).advancePC = _
    rw [x74,leftShift]
  obtain ⟨s76,h76,p75,x75,r75,m75⟩ := register ha h75 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 8) 60 59) rfl rfl rfl 8 (by decide) _ cpu75 [] (Event.mk.injEq .. |>.mpr ⟨h75.pc,h75.sp,rfl,rfl⟩)
  have b76 : s76.mem.read8 = s.mem.read8 := by rw [m75];exact b75
  have cpu76 : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 4) (r 8) .LSL 0) s76 = (put s76 6 (addr (a.out+ws.size*16))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 6) (r 4) (r 8)) s76 = _
    rw [addRegStep,r75 4 (by decide) (by decide),r74 4 (by decide) (by decide),r73 4 (by decide) (by decide),g4,x75]
    exact congrArg (fun w => (put s76 6 w).advancePC) ((BitVec.ofNat_add (a.out) (ws.size*16)).symm)
  obtain ⟨s77,h77,p76,x76,r76,m76⟩ := register ha h76 (by decide)
    (op:=.addSubShift .W64 .ADD (r 6) (r 4) (r 8) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu76 [] (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have b77 : s77.mem.read8 = s.mem.read8 := by rw [m76];exact b76
  have cpu77 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 8) .LSL 0) s77 = (put s77 8 (addr (ws.size*16+ws.size*16))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 8) (r 8)) s77 = _
    rw [addRegStep,r76 8 (by decide) (by decide),x75]
    exact congrArg (fun w => (put s77 8 w).advancePC) ((BitVec.ofNat_add (ws.size*16) (ws.size*16)).symm)
  obtain ⟨s78,h78,p77,x77,r77,m77⟩ := register ha h77 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 8) (r 8) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu77 [] (Event.mk.injEq .. |>.mpr ⟨h77.pc,h77.sp,rfl,rfl⟩)
  have b78 : s78.mem.read8 = s.mem.read8 := by rw [m77];exact b77
  have cpu78 : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 6) (r 8) .LSL 0) s78 = (put s78 6 (addr (dest a ws.size))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 6) (r 6) (r 8)) s78 = _
    rw [addRegStep,r77 6 (by decide) (by decide),x76,x77]
    exact congrArg (fun w => (put s78 6 w).advancePC) (rowEnd a.out ws.size 16)
  obtain ⟨s79,h79,p78,x78,r78,m78⟩ := register ha h78 (by decide)
    (op:=.addSubShift .W64 .ADD (r 6) (r 6) (r 8) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu78 [] (Event.mk.injEq .. |>.mpr ⟨h78.pc,h78.sp,rfl,rfl⟩)
  have b79 : s79.mem.read8 = s.mem.read8 := by rw [m78];exact b78
  obtain ⟨s80,h80,p79,x79,r79,m79⟩ := readAt ha h79 (by decide) 8 4 0 (by decide) rfl
    (readOut ha h79 (outSpan he (off:=0) (by decide) (by decide)))
    (by rw [r78 4 (by decide) (by decide),r77 4 (by decide) (by decide),r76 4 (by decide) (by decide),r75 4 (by decide) (by decide),r74 4 (by decide) (by decide),r73 4 (by decide) (by decide),g4];exact BitVec.add_zero _) (next.toNat) (by rw [b79];exact pub.index.2)
  have b80 : s80.mem.read8 = s.mem.read8 := by rw [m79];exact b79
  have cpu80 : e.prog.evalInst (.moveWide .W64 .MOVN (r 14) 0 0) s80 = (put s80 14 (addr (2^64-1))).advancePC := by
    rfl
  obtain ⟨s81,h81,p80,x80,r80,m80⟩ := register ha h80 (by decide)
    (op:=.moveWide .W64 .MOVN (r 14) 0 0) rfl rfl rfl 14 (by decide) _ cpu80 [] (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  have b81 : s81.mem.read8 = s.mem.read8 := by rw [m80];exact b80
  obtain ⟨s82,h82,p81,flags81,m81,r81⟩ := compareStep ha h81 (by decide) 8 14 rfl
  have b82 : s82.mem.read8 = s.mem.read8 := by rw [m81];exact b81
  obtain ⟨s83,h83,p82,m82,r82⟩ := branch ha h82 (by decide) (j:=148) .EQ 264
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (next.toNat = 2^64-1)
    (by rw [flags81];simp only [ConditionHolds,subZ];rw [r80 8 (by decide) (by decide),x79,x80];exact last next)
  have b83 : s83.mem.read8 = s.mem.read8 := by rw [m82];exact b82
  exact ⟨_,
    h83,
    (((((((((p73.join p74).join p75).join p76).join p77).join p78).join p79).join p80).join p81).join p82),
    b83,
    (by rw [r82 0, r81 0, r80 0 (by decide) (by decide), r79 0 (by decide) (by decide), r78 0 (by decide) (by decide), r77 0 (by decide) (by decide), r76 0 (by decide) (by decide), r75 0 (by decide) (by decide), r74 0 (by decide) (by decide), r73 0 (by decide) (by decide), g0]),
    (by rw [r82 2, r81 2, r80 2 (by decide) (by decide), r79 2 (by decide) (by decide), r78 2 (by decide) (by decide), r77 2 (by decide) (by decide), r76 2 (by decide) (by decide), r75 2 (by decide) (by decide), r74 2 (by decide) (by decide), r73 2 (by decide) (by decide), g2]),
    (by rw [r82 4, r81 4, r80 4 (by decide) (by decide), r79 4 (by decide) (by decide), r78 4 (by decide) (by decide), r77 4 (by decide) (by decide), r76 4 (by decide) (by decide), r75 4 (by decide) (by decide), r74 4 (by decide) (by decide), r73 4 (by decide) (by decide), g4]),
    (by rw [r82 11, r81 11, r80 11 (by decide) (by decide), r79 11 (by decide) (by decide), r78 11 (by decide) (by decide), r77 11 (by decide) (by decide), r76 11 (by decide) (by decide), r75 11 (by decide) (by decide), r74 11 (by decide) (by decide), r73 11 (by decide) (by decide), g11]),
    (by rw [r82 9, r81 9, r80 9 (by decide) (by decide), r79 9 (by decide) (by decide), r78 9 (by decide) (by decide), r77 9 (by decide) (by decide), r76 9 (by decide) (by decide), r75 9 (by decide) (by decide), r74 9 (by decide) (by decide), r73 9 (by decide) (by decide), g9]),
    (by rw [r82 10, r81 10, r80 10 (by decide) (by decide), r79 10 (by decide) (by decide), r78 10 (by decide) (by decide), r77 10 (by decide) (by decide), r76 10 (by decide) (by decide), r75 10 (by decide) (by decide), r74 10 (by decide) (by decide), r73 10 (by decide) (by decide), g10]),
    (by rw [r82 12, r81 12, r80 12 (by decide) (by decide), r79 12 (by decide) (by decide), r78 12 (by decide) (by decide), r77 12 (by decide) (by decide), r76 12 (by decide) (by decide), r75 12 (by decide) (by decide), r74 12 (by decide) (by decide), r73 12 (by decide) (by decide), g12]),
    (by rw [r82 13, r81 13, r80 13 (by decide) (by decide), r79 13 (by decide) (by decide), r78 13 (by decide) (by decide), r77 13 (by decide) (by decide), r76 13 (by decide) (by decide), r75 13 (by decide) (by decide), r74 13 (by decide) (by decide), r73 13 (by decide) (by decide), g13]),
    (by rw [r82 5, r81 5, r80 5 (by decide) (by decide), r79 5 (by decide) (by decide), r78 5 (by decide) (by decide), r77 5 (by decide) (by decide), r76 5 (by decide) (by decide), r75 5 (by decide) (by decide), r74 5 (by decide) (by decide), r73 5 (by decide) (by decide), g5]),
    (by rw [r82 7, r81 7, r80 7 (by decide) (by decide), r79 7 (by decide) (by decide), r78 7 (by decide) (by decide), r77 7 (by decide) (by decide), r76 7 (by decide) (by decide), r75 7 (by decide) (by decide), r74 7 (by decide) (by decide), r73 7 (by decide) (by decide), g7]),
    (by rw [r82 1, r81 1, r80 1 (by decide) (by decide), r79 1 (by decide) (by decide), r78 1 (by decide) (by decide), r77 1 (by decide) (by decide), r76 1 (by decide) (by decide), r75 1 (by decide) (by decide), r74 1 (by decide) (by decide), x73]),
    (by rw [r82 3, r81 3, r80 3 (by decide) (by decide), r79 3 (by decide) (by decide), r78 3 (by decide) (by decide), r77 3 (by decide) (by decide), r76 3 (by decide) (by decide), r75 3 (by decide) (by decide), r74 3 (by decide) (by decide), r73 3 (by decide) (by decide), g3]),
    (by rw [r82 6, r81 6, r80 6 (by decide) (by decide), r79 6 (by decide) (by decide), x78]),
    (by rw [r82 8, r81 8, r80 8 (by decide) (by decide), x79])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
