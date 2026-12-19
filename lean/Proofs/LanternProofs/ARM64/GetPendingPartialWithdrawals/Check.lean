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

def checkLog (e : Env) (a : Args) : List Event := [
    ev e 97 (rd (a.out+32) 8),
    ev e 98,
    ev e 99,
    ev e 100,
    ev e 101,
    ev e 102 (rd (a.out+0) 8),
    ev e 103,
    ev e 104,
    ev e 105]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e 97 s)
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
    (g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx)) :
    ∃ t, Ready e (if next.toNat = 2^64-1 then 168 else 106) t ∧
      Segment e s t (checkLog e a) ∧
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
      get t 1 = addr (amount.toNat) ∧
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (dest a ws.size) ∧
      get t 8 = addr (next.toNat) := by
  let s97 := s
  have h97 : Ready e 97 s97 := h
  have b97 : s97.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s98,h98,p97,x97,r97,m97⟩ := readAt ha h97 (by decide) 8 4 32 (by decide) rfl
    (readOut ha h97 (outSpan he (off:=32) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 32).symm) (ws.size) (by rw [b97];exact pub.count.2)
  have b98 : s98.mem.read8 = s.mem.read8 := by rw [m97]
  have cpu98 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 8) 60 59) s98 = (put s98 8 (addr (ws.size*16))).advancePC := by
    change (put s98 8 (get s98 8 <<< (4:Nat))).advancePC = _
    rw [x97,leftShift]
  obtain ⟨s99,h99,p98,x98,r98,m98⟩ := register ha h98 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 8) 60 59) rfl rfl rfl 8 (by decide) _ cpu98 [] (Event.mk.injEq .. |>.mpr ⟨h98.pc,h98.sp,rfl,rfl⟩)
  have b99 : s99.mem.read8 = s.mem.read8 := by rw [m98];exact b98
  have cpu99 : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 4) (r 8) .LSL 0) s99 = (put s99 6 (addr (a.out+ws.size*16))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 6) (r 4) (r 8)) s99 = _
    rw [addRegStep,r98 4 (by decide) (by decide),r97 4 (by decide) (by decide),g4,x98]
    exact congrArg (fun w => (put s99 6 w).advancePC) ((BitVec.ofNat_add (a.out) (ws.size*16)).symm)
  obtain ⟨s100,h100,p99,x99,r99,m99⟩ := register ha h99 (by decide)
    (op:=.addSubShift .W64 .ADD (r 6) (r 4) (r 8) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu99 [] (Event.mk.injEq .. |>.mpr ⟨h99.pc,h99.sp,rfl,rfl⟩)
  have b100 : s100.mem.read8 = s.mem.read8 := by rw [m99];exact b99
  have cpu100 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 8) .LSL 0) s100 = (put s100 8 (addr (ws.size*16+ws.size*16))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 8) (r 8)) s100 = _
    rw [addRegStep,r99 8 (by decide) (by decide),x98]
    exact congrArg (fun w => (put s100 8 w).advancePC) ((BitVec.ofNat_add (ws.size*16) (ws.size*16)).symm)
  obtain ⟨s101,h101,p100,x100,r100,m100⟩ := register ha h100 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 8) (r 8) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu100 [] (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  have b101 : s101.mem.read8 = s.mem.read8 := by rw [m100];exact b100
  have cpu101 : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 6) (r 8) .LSL 0) s101 = (put s101 6 (addr (dest a ws.size))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 6) (r 6) (r 8)) s101 = _
    rw [addRegStep,r100 6 (by decide) (by decide),x99,x100]
    exact congrArg (fun w => (put s101 6 w).advancePC) (rowEnd a.out ws.size 16)
  obtain ⟨s102,h102,p101,x101,r101,m101⟩ := register ha h101 (by decide)
    (op:=.addSubShift .W64 .ADD (r 6) (r 6) (r 8) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu101 [] (Event.mk.injEq .. |>.mpr ⟨h101.pc,h101.sp,rfl,rfl⟩)
  have b102 : s102.mem.read8 = s.mem.read8 := by rw [m101];exact b101
  obtain ⟨s103,h103,p102,x102,r102,m102⟩ := readAt ha h102 (by decide) 8 4 0 (by decide) rfl
    (readOut ha h102 (outSpan he (off:=0) (by decide) (by decide)))
    (by rw [r101 4 (by decide) (by decide),r100 4 (by decide) (by decide),r99 4 (by decide) (by decide),r98 4 (by decide) (by decide),r97 4 (by decide) (by decide),g4];exact BitVec.add_zero _) (next.toNat) (by rw [b102];exact pub.index.2)
  have b103 : s103.mem.read8 = s.mem.read8 := by rw [m102];exact b102
  have cpu103 : e.prog.evalInst (.moveWide .W64 .MOVN (r 14) 0 0) s103 = (put s103 14 (addr (2^64-1))).advancePC := by
    rfl
  obtain ⟨s104,h104,p103,x103,r103,m103⟩ := register ha h103 (by decide)
    (op:=.moveWide .W64 .MOVN (r 14) 0 0) rfl rfl rfl 14 (by decide) _ cpu103 [] (Event.mk.injEq .. |>.mpr ⟨h103.pc,h103.sp,rfl,rfl⟩)
  have b104 : s104.mem.read8 = s.mem.read8 := by rw [m103];exact b103
  obtain ⟨s105,h105,p104,flags104,m104,r104⟩ := compareStep ha h104 (by decide) 8 14 rfl
  have b105 : s105.mem.read8 = s.mem.read8 := by rw [m104];exact b104
  obtain ⟨s106,h106,p105,m105,r105⟩ := branch ha h105 (by decide) (j:=168) .EQ 252
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (next.toNat = 2^64-1)
    (by rw [flags104];simp only [ConditionHolds,subZ];rw [r103 8 (by decide) (by decide),x102,x103];exact last next)
  have b106 : s106.mem.read8 = s.mem.read8 := by rw [m105];exact b105
  exact ⟨_,
    h106,
    ((((((((p97.join p98).join p99).join p100).join p101).join p102).join p103).join p104).join p105),
    b106,
    (by rw [r105 0, r104 0, r103 0 (by decide) (by decide), r102 0 (by decide) (by decide), r101 0 (by decide) (by decide), r100 0 (by decide) (by decide), r99 0 (by decide) (by decide), r98 0 (by decide) (by decide), r97 0 (by decide) (by decide), g0]),
    (by rw [r105 2, r104 2, r103 2 (by decide) (by decide), r102 2 (by decide) (by decide), r101 2 (by decide) (by decide), r100 2 (by decide) (by decide), r99 2 (by decide) (by decide), r98 2 (by decide) (by decide), r97 2 (by decide) (by decide), g2]),
    (by rw [r105 4, r104 4, r103 4 (by decide) (by decide), r102 4 (by decide) (by decide), r101 4 (by decide) (by decide), r100 4 (by decide) (by decide), r99 4 (by decide) (by decide), r98 4 (by decide) (by decide), r97 4 (by decide) (by decide), g4]),
    (by rw [r105 11, r104 11, r103 11 (by decide) (by decide), r102 11 (by decide) (by decide), r101 11 (by decide) (by decide), r100 11 (by decide) (by decide), r99 11 (by decide) (by decide), r98 11 (by decide) (by decide), r97 11 (by decide) (by decide), g11]),
    (by rw [r105 9, r104 9, r103 9 (by decide) (by decide), r102 9 (by decide) (by decide), r101 9 (by decide) (by decide), r100 9 (by decide) (by decide), r99 9 (by decide) (by decide), r98 9 (by decide) (by decide), r97 9 (by decide) (by decide), g9]),
    (by rw [r105 10, r104 10, r103 10 (by decide) (by decide), r102 10 (by decide) (by decide), r101 10 (by decide) (by decide), r100 10 (by decide) (by decide), r99 10 (by decide) (by decide), r98 10 (by decide) (by decide), r97 10 (by decide) (by decide), g10]),
    (by rw [r105 12, r104 12, r103 12 (by decide) (by decide), r102 12 (by decide) (by decide), r101 12 (by decide) (by decide), r100 12 (by decide) (by decide), r99 12 (by decide) (by decide), r98 12 (by decide) (by decide), r97 12 (by decide) (by decide), g12]),
    (by rw [r105 13, r104 13, r103 13 (by decide) (by decide), r102 13 (by decide) (by decide), r101 13 (by decide) (by decide), r100 13 (by decide) (by decide), r99 13 (by decide) (by decide), r98 13 (by decide) (by decide), r97 13 (by decide) (by decide), g13]),
    (by rw [r105 5, r104 5, r103 5 (by decide) (by decide), r102 5 (by decide) (by decide), r101 5 (by decide) (by decide), r100 5 (by decide) (by decide), r99 5 (by decide) (by decide), r98 5 (by decide) (by decide), r97 5 (by decide) (by decide), g5]),
    (by rw [r105 7, r104 7, r103 7 (by decide) (by decide), r102 7 (by decide) (by decide), r101 7 (by decide) (by decide), r100 7 (by decide) (by decide), r99 7 (by decide) (by decide), r98 7 (by decide) (by decide), r97 7 (by decide) (by decide), g7]),
    (by rw [r105 1, r104 1, r103 1 (by decide) (by decide), r102 1 (by decide) (by decide), r101 1 (by decide) (by decide), r100 1 (by decide) (by decide), r99 1 (by decide) (by decide), r98 1 (by decide) (by decide), r97 1 (by decide) (by decide), g1]),
    (by rw [r105 3, r104 3, r103 3 (by decide) (by decide), r102 3 (by decide) (by decide), r101 3 (by decide) (by decide), r100 3 (by decide) (by decide), r99 3 (by decide) (by decide), r98 3 (by decide) (by decide), r97 3 (by decide) (by decide), g3]),
    (by rw [r105 6, r104 6, r103 6 (by decide) (by decide), r102 6 (by decide) (by decide), x101]),
    (by rw [r105 8, r104 8, r103 8 (by decide) (by decide), x102])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
