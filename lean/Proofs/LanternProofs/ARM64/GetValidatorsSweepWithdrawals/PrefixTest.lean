import LanternProofs.ValidatorSweepAmounts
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

def prefixtestLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 71,
    ev e 72 (rd (field a+0) 8),
    ev e 73,
    ev e 74,
    ev e 75,
    ev e 76 (rd (source a idx+48) 1),
    ev e 77,
    ev e 78]


theorem runPrefixTest (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (safe : sum.toNat ≤ balance m a idx)
    (hi : idx < a.validators)
    (h : Ready e 71 s)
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
    (g8 : get s 8 = addr (balance m a idx)) :
    ∃ t, Ready e (if prefixByte m a idx = 1 then 81 else 79) t ∧
      Segment e s t (prefixtestLog e a idx) ∧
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
      get t 1 = addr ((net m a idx sum).toNat) ∧
      get t 3 = addr (source a idx) ∧
      get t 8 = addr (prefixByte m a idx) := by
  let s71 := s
  have h71 : Ready e 71 s71 := h
  have b71 : s71.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu71 : e.prog.evalInst (.addSubShift .W64 .SUB (r 1) (r 8) (r 1) .LSL 0) s71 = (put s71 1 (addr ((net m a idx sum).toNat))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 1) (r 8) (r 1)) s71 = _;rw [subRegStep,g8,g1,netWord safe]
  obtain ⟨s72,h72,p71,x71,r71,m71⟩ := register ha h71 (by decide)
    (op:=.addSubShift .W64 .SUB (r 1) (r 8) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu71 [] (Event.mk.injEq .. |>.mpr ⟨h71.pc,h71.sp,rfl,rfl⟩)
  have b72 : s72.mem.read8 = s.mem.read8 := by rw [m71]
  obtain ⟨s73,h73,p72,x72,r72,m72⟩ := readAt ha h72 (by decide) 3 9 0 (by decide) rfl
    (inRead ha h72 (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).rd)
    (by rw [r71 9 (by decide) (by decide),g9];exact BitVec.add_zero _) (a.offset) (by rw [b72];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off)
  have b73 : s73.mem.read8 = s.mem.read8 := by rw [m72];exact b72
  have cpu73 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) s73 = (put s73 3 (addr (base a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 0) (r 3)) s73 = _
    rw [addRegStep,r72 0 (by decide) (by decide),r71 0 (by decide) (by decide),g0,x72]
    exact congrArg (fun w => (put s73 3 w).advancePC) ((BitVec.ofNat_add (a.state) (a.offset)).symm)
  obtain ⟨s74,h74,p73,x73,r73,m73⟩ := register ha h73 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu73 [] (Event.mk.injEq .. |>.mpr ⟨h73.pc,h73.sp,rfl,rfl⟩)
  have b74 : s74.mem.read8 = s.mem.read8 := by rw [m73];exact b73
  have cpu74 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 5) 57 56) s74 = (put s74 8 (addr (idx*128))).advancePC := by
    change (put s74 8 (get s74 5 <<< (7:Nat))).advancePC = _
    rw [r73 5 (by decide) (by decide),r72 5 (by decide) (by decide),r71 5 (by decide) (by decide),g5,leftShift]
  obtain ⟨s75,h75,p74,x74,r74,m74⟩ := register ha h74 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 5) 57 56) rfl rfl rfl 8 (by decide) _ cpu74 [] (Event.mk.injEq .. |>.mpr ⟨h74.pc,h74.sp,rfl,rfl⟩)
  have b75 : s75.mem.read8 = s.mem.read8 := by rw [m74];exact b74
  have cpu75 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) s75 = (put s75 3 (addr (source a idx))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 3) (r 8)) s75 = _
    rw [addRegStep,r74 3 (by decide) (by decide),x73,x74]
    exact congrArg (fun w => (put s75 3 w).advancePC) ((BitVec.ofNat_add (base a) (idx*128)).symm)
  obtain ⟨s76,h76,p75,x75,r75,m75⟩ := register ha h75 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu75 [] (Event.mk.injEq .. |>.mpr ⟨h75.pc,h75.sp,rfl,rfl⟩)
  have b76 : s76.mem.read8 = s.mem.read8 := by rw [m75];exact b75
  obtain ⟨s77,h77,p76,x76,r76,m76⟩ := readOne ha h76 (by decide) 8 3 48 (by decide) rfl
    (itemSpan he hi (off:=48) (n:=1) (by decide)).fit (itemSpan he hi (off:=48) (n:=1) (by decide)).rd
    (by rw [x75];exact (BitVec.ofNat_add (source a idx) 48).symm) (prefixByte m a idx) (by rw [b76];exact (read.read he (itemSpan he hi (off:=48) (n:=1) (by decide))).trans (prefixRead _ _ _))
  have b77 : s77.mem.read8 = s.mem.read8 := by rw [m76];exact b76
  obtain ⟨s78,h78,p77,flags77,m77,r77⟩ := cmpConstant ha h77 (by decide) 8 0x1 rfl
  have b78 : s78.mem.read8 = s.mem.read8 := by rw [m77];exact b77
  obtain ⟨s79,h79,p78,m78,r78⟩ := branch ha h78 (by decide) (j:=81) .EQ 12
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (prefixByte m a idx = 1)
    (by rw [flags77];simp only [ConditionHolds,subZ];rw [x76];exact wordEq (prefixLt _ _ _) (by decide : 1 < 2^64))
  have b79 : s79.mem.read8 = s.mem.read8 := by rw [m78];exact b78
  exact ⟨_,
    h79,
    (((((((p71.join p72).join p73).join p74).join p75).join p76).join p77).join p78),
    b79,
    (by rw [r78 0, r77 0, r76 0 (by decide) (by decide), r75 0 (by decide) (by decide), r74 0 (by decide) (by decide), r73 0 (by decide) (by decide), r72 0 (by decide) (by decide), r71 0 (by decide) (by decide), g0]),
    (by rw [r78 2, r77 2, r76 2 (by decide) (by decide), r75 2 (by decide) (by decide), r74 2 (by decide) (by decide), r73 2 (by decide) (by decide), r72 2 (by decide) (by decide), r71 2 (by decide) (by decide), g2]),
    (by rw [r78 4, r77 4, r76 4 (by decide) (by decide), r75 4 (by decide) (by decide), r74 4 (by decide) (by decide), r73 4 (by decide) (by decide), r72 4 (by decide) (by decide), r71 4 (by decide) (by decide), g4]),
    (by rw [r78 11, r77 11, r76 11 (by decide) (by decide), r75 11 (by decide) (by decide), r74 11 (by decide) (by decide), r73 11 (by decide) (by decide), r72 11 (by decide) (by decide), r71 11 (by decide) (by decide), g11]),
    (by rw [r78 9, r77 9, r76 9 (by decide) (by decide), r75 9 (by decide) (by decide), r74 9 (by decide) (by decide), r73 9 (by decide) (by decide), r72 9 (by decide) (by decide), r71 9 (by decide) (by decide), g9]),
    (by rw [r78 10, r77 10, r76 10 (by decide) (by decide), r75 10 (by decide) (by decide), r74 10 (by decide) (by decide), r73 10 (by decide) (by decide), r72 10 (by decide) (by decide), r71 10 (by decide) (by decide), g10]),
    (by rw [r78 12, r77 12, r76 12 (by decide) (by decide), r75 12 (by decide) (by decide), r74 12 (by decide) (by decide), r73 12 (by decide) (by decide), r72 12 (by decide) (by decide), r71 12 (by decide) (by decide), g12]),
    (by rw [r78 13, r77 13, r76 13 (by decide) (by decide), r75 13 (by decide) (by decide), r74 13 (by decide) (by decide), r73 13 (by decide) (by decide), r72 13 (by decide) (by decide), r71 13 (by decide) (by decide), g13]),
    (by rw [r78 5, r77 5, r76 5 (by decide) (by decide), r75 5 (by decide) (by decide), r74 5 (by decide) (by decide), r73 5 (by decide) (by decide), r72 5 (by decide) (by decide), r71 5 (by decide) (by decide), g5]),
    (by rw [r78 7, r77 7, r76 7 (by decide) (by decide), r75 7 (by decide) (by decide), r74 7 (by decide) (by decide), r73 7 (by decide) (by decide), r72 7 (by decide) (by decide), r71 7 (by decide) (by decide), g7]),
    (by rw [r78 1, r77 1, r76 1 (by decide) (by decide), r75 1 (by decide) (by decide), r74 1 (by decide) (by decide), r73 1 (by decide) (by decide), r72 1 (by decide) (by decide), x71]),
    (by rw [r78 3, r77 3, r76 3 (by decide) (by decide), x75]),
    (by rw [r78 8, r77 8, x76])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
