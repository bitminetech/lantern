import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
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

def checkLog (e : Env) (a : Args) : List Event := [
    ev e 12 (rd (a.number) 8),
    ev e 13,
    ev e 14,
    ev e 15,
    ev e 16]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 12 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.number))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (field a))
    (g2 : get s 2 = addr (count a)) :
    ∃ t, Ready e (if room a < count a then 49 else 17) t ∧
      Segment e s t (checkLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.first) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (field a) ∧
      get t 2 = addr (count a) := by
  let s12 := s
  have h12 : Ready e 12 s12 := h
  have b12 : s12.mem.read8 = m := orig
  obtain ⟨s13,h13,p12,x12,r12,m12⟩ := readAt ha h12 (by decide) 1 1 0 (by decide) rfl
    (inRead ha h12 (indexSpan he).fit (indexSpan he).rd)
    (by rw [g1];exact BitVec.add_zero _) (a.first) (by rw [b12];exact he.index)
  have b13 : s13.mem.read8 = m := by rw [m12];exact b12
  have cpu13 : e.prog.evalInst (.moveWide .W64 .MOVN (r 4) 0 0) s13 = (put s13 4 (addr (2^64-1))).advancePC := by
    rfl
  obtain ⟨s14,h14,p13,x13,r13,m13⟩ := register ha h13 (by decide)
    (op:=.moveWide .W64 .MOVN (r 4) 0 0) rfl rfl rfl 4 (by decide) _ cpu13 [] (Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,rfl,rfl⟩)
  have b14 : s14.mem.read8 = m := by rw [m13];exact b13
  have cpu14 : e.prog.evalInst (.addSubShift .W64 .SUB (r 4) (r 4) (r 1) .LSL 0) s14 = (put s14 4 (addr (room a))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 4) (r 4) (r 1)) s14 = _
    rw [subRegStep,x13,r13 1 (by decide) (by decide),x12]
    exact congrArg (fun w => (put s14 4 w).advancePC) (roomEq he)
  obtain ⟨s15,h15,p14,x14,r14,m14⟩ := register ha h14 (by decide)
    (op:=.addSubShift .W64 .SUB (r 4) (r 4) (r 1) .LSL 0) rfl rfl rfl 4 (by decide) _ cpu14 [] (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩)
  have b15 : s15.mem.read8 = m := by rw [m14];exact b14
  obtain ⟨s16,h16,p15,flags15,m15,r15⟩ := compareStep ha h15 (by decide) 4 2 rfl
  have b16 : s16.mem.read8 = m := by rw [m15];exact b15
  obtain ⟨s17,h17,p16,m16,r16⟩ := branch ha h16 (by decide) (j:=49) .CC 132
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (room a < count a)
    (by
      rw [flags15,subZero (get s15 4) (get s15 2)]
      rw [x14,r14 2 (by decide) (by decide),r13 2 (by decide) (by decide),r12 2 (by decide) (by decide),g2,AddBuilderToRegistry.addrVal (roomLt a),AddBuilderToRegistry.addrVal (countLt a)])
  have b17 : s17.mem.read8 = m := by rw [m16];exact b16
  exact ⟨_,
    h17,
    ((((p12.join p13).join p14).join p15).join p16),
    b17,
    (by rw [r16 0, r15 0, r14 0 (by decide) (by decide), r13 0 (by decide) (by decide), r12 0 (by decide) (by decide), g0]),
    (by rw [r16 1, r15 1, r14 1 (by decide) (by decide), r13 1 (by decide) (by decide), x12]),
    (by rw [r16 3, r15 3, r14 3 (by decide) (by decide), r13 3 (by decide) (by decide), r12 3 (by decide) (by decide), g3]),
    (by rw [r16 5, r15 5, r14 5 (by decide) (by decide), r13 5 (by decide) (by decide), r12 5 (by decide) (by decide), g5]),
    (by rw [r16 2, r15 2, r14 2 (by decide) (by decide), r13 2 (by decide) (by decide), r12 2 (by decide) (by decide), g2])⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
