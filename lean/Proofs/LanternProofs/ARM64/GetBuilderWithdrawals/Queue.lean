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

def queueLog (e : Env) (a : Args) : List Event := [
    ev e 4,
    ev e 5,
    ev e 6,
    ev e 7,
    ev e 8 (rd (field a+8) 8),
    ev e 9,
    ev e 10]


theorem runQueue (ha : admitted e m a) (he : Entry m a)
    (valid : ¬limit a < a.used)
    (h : Ready e 4 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.number))
    (g2 : get s 2 = addr (limit a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (a.used)) :
    ∃ t, Ready e (if space a < a.queued then 12 else 11) t ∧
      Segment e s t (queueLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.number) ∧
      get t 2 = addr (space a) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (field a) ∧
      get t 4 = addr (a.queued) := by
  let s4 := s
  have h4 : Ready e 4 s4 := h
  have b4 : s4.mem.read8 = m := orig
  have cpu4 : e.prog.evalInst (.addSubShift .W64 .SUB (r 2) (r 2) (r 4) .LSL 0) s4 = (put s4 2 (addr (space a))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 2) (r 2) (r 4)) s4 = _
    rw [subRegStep,g2,g4]
    exact congrArg (fun w => (put s4 2 w).advancePC) (spaceEq valid)
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by decide)
    (op:=.addSubShift .W64 .SUB (r 2) (r 2) (r 4) .LSL 0) rfl rfl rfl 2 (by decide) _ cpu4 [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have b5 : s5.mem.read8 = m := by rw [m4];exact b4
  have cpu5 : e.prog.evalInst (movZ 5 (if a.preset = .mainnet then 0xd710 else 11544)) s5 = (put s5 5 (addr ((if a.preset = .mainnet then 0xd710 else 11544)))).advancePC := by
    rw [movZStep];cases a.preset <;> rfl
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := register ha h5 (by decide)
    (op:=movZ 5 (if a.preset = .mainnet then 0xd710 else 11544)) rfl rfl rfl 5 (by decide) _ cpu5 [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  have b6 : s6.mem.read8 = m := by rw [m5];exact b5
  have cpu6 : e.prog.evalInst (.moveWide .W64 .MOVK (r 5) (if a.preset = .mainnet then 41 else 0) 16) s6 = (put s6 5 (addr (AddBuilderToRegistry.lastField a.preset))).advancePC := by
    change (put s6 5 ((get s6 5 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x5];cases a.preset <;> rfl
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := register ha h6 (by decide)
    (op:=.moveWide .W64 .MOVK (r 5) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 5 (by decide) _ cpu6 [] (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  have b7 : s7.mem.read8 = m := by rw [m6];exact b6
  have cpu7 : e.prog.evalInst (.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) s7 = (put s7 5 (addr (field a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) s7 = _
    rw [addRegStep,r6 0 (by decide) (by decide),r5 0 (by decide) (by decide),r4 0 (by decide) (by decide),g0,x6]
    exact congrArg (fun w => (put s7 5 w).advancePC) ((BitVec.ofNat_add a.state (AddBuilderToRegistry.lastField a.preset)).symm)
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := register ha h7 (by decide)
    (op:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu7 [] (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  have b8 : s8.mem.read8 = m := by rw [m7];exact b7
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := readAt ha h8 (by decide) 4 5 8 (by decide) rfl
    (inRead ha h8 (fieldSpan he 8 (.inr rfl)).fit (fieldSpan he 8 (.inr rfl)).rd)
    (by rw [x7];exact (BitVec.ofNat_add (field a) 8).symm) (a.queued) (by rw [b8];exact he.length)
  have b9 : s9.mem.read8 = m := by rw [m8];exact b8
  obtain ⟨s10,h10,p9,flags9,m9,r9⟩ := compareStep ha h9 (by decide) 2 4 rfl
  have b10 : s10.mem.read8 = m := by rw [m9];exact b9
  obtain ⟨s11,h11,p10,m10,r10⟩ := branch ha h10 (by decide) (j:=12) .CC 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (space a < a.queued)
    (by
      rw [flags9,subZero (get s9 2) (get s9 4)]
      rw [r8 2 (by decide) (by decide),r7 2 (by decide) (by decide),r6 2 (by decide) (by decide),r5 2 (by decide) (by decide),x4,x8,AddBuilderToRegistry.addrVal (spaceLt a),AddBuilderToRegistry.addrVal (he.queuedLt)])
  have b11 : s11.mem.read8 = m := by rw [m10];exact b10
  exact ⟨_,
    h11,
    ((((((p4.join p5).join p6).join p7).join p8).join p9).join p10),
    b11,
    (by rw [r10 0, r9 0, r8 0 (by decide) (by decide), r7 0 (by decide) (by decide), r6 0 (by decide) (by decide), r5 0 (by decide) (by decide), r4 0 (by decide) (by decide), g0]),
    (by rw [r10 1, r9 1, r8 1 (by decide) (by decide), r7 1 (by decide) (by decide), r6 1 (by decide) (by decide), r5 1 (by decide) (by decide), r4 1 (by decide) (by decide), g1]),
    (by rw [r10 2, r9 2, r8 2 (by decide) (by decide), r7 2 (by decide) (by decide), r6 2 (by decide) (by decide), r5 2 (by decide) (by decide), x4]),
    (by rw [r10 3, r9 3, r8 3 (by decide) (by decide), r7 3 (by decide) (by decide), r6 3 (by decide) (by decide), r5 3 (by decide) (by decide), r4 3 (by decide) (by decide), g3]),
    (by rw [r10 5, r9 5, r8 5 (by decide) (by decide), x7]),
    (by rw [r10 4, r9 4, x8])⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
