import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def roomLog (e : Env) (a : Args) : List Event := [
    ev e 0,
    ev e 1,
    ev e 2,
    ev e 3 (rd (field a+8) 8),
    ev e 4,
    ev e 5,
    ev e 6,
    ev e 7,
    ev e 8,
    ev e 9 (rd (a.scratch) 8),
    ev e 10,
    ev e 11]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 0)
    (h : Ready e 0 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.config))
    (g2 : get s 2 = addr (a.scratch))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e (if a.capacity < need a then 78 else 12) t ∧
      Segment e s t (roomLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.config) ∧
      get t 3 = addr (a.out) ∧
      get t 7 = addr (a.validators) ∧
      get t 10 = addr (field a) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : s0.mem.read8 = s.mem.read8 := rfl
  have cpu0 : e.prog.evalInst (movZ 10 (if a.preset = .mainnet then 296 else 4392)) s0 = (put s0 10 (addr (if a.preset = .mainnet then 0x128 else 0x1128))).advancePC := by
    rw [movZStep];cases a.preset <;> rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=movZ 10 (if a.preset = .mainnet then 296 else 4392)) rfl rfl rfl 10 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : s1.mem.read8 = s.mem.read8 := by rw [m0]
  have cpu1 : e.prog.evalInst (.moveWide .W64 .MOVK (r 10) (if a.preset = .mainnet then 8 else 0) 16) s1 = (put s1 10 (addr (validatorsOffset a.preset))).advancePC := by
    change (put s1 10 ((get s1 10 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 8 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x0];cases a.preset <;> rfl
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.moveWide .W64 .MOVK (r 10) (if a.preset = .mainnet then 8 else 0) 16) rfl rfl rfl 10 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = s.mem.read8 := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) s2 = (put s2 10 (addr (field a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 10) (r 0) (r 10)) s2 = _
    rw [addRegStep,r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x1]
    exact congrArg (fun w => (put s2 10 w).advancePC) ((BitVec.ofNat_add (a.state) (validatorsOffset a.preset)).symm)
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) rfl rfl rfl 10 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : s3.mem.read8 = s.mem.read8 := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := readAt ha h3 (by decide) 7 10 8 (by decide) rfl
    (inRead ha h3 (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd)
    (by rw [x2];exact (BitVec.ofNat_add (field a) 8).symm) (a.validators) (by rw [b3];exact (read.read (Nat.zero_le _) (fieldSpan he (off:=8) (by decide)).toInput).trans he.validators.countEq)
  have b4 : s4.mem.read8 = s.mem.read8 := by rw [m3];exact b3
  have cpu4 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 7) (r 7) .LSL 0) s4 = (put s4 8 (addr (a.validators+a.validators))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 7) (r 7)) s4 = _
    rw [addRegStep,x3]
    exact congrArg (fun w => (put s4 8 w).advancePC) ((BitVec.ofNat_add (a.validators) (a.validators)).symm)
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 7) (r 7) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu4 [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have b5 : s5.mem.read8 = s.mem.read8 := by rw [m4];exact b4
  have cpu5 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0) s5 = (put s5 8 (addr (a.validators+a.validators+a.validators))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 8) (r 7)) s5 = _
    rw [addRegStep,x4,r4 7 (by decide) (by decide),x3]
    exact congrArg (fun w => (put s5 8 w).advancePC) ((BitVec.ofNat_add (a.validators+a.validators) (a.validators)).symm)
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := register ha h5 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu5 [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  have b6 : s6.mem.read8 = s.mem.read8 := by rw [m5];exact b5
  have cpu6 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 8) 61 60) s6 = (put s6 8 (addr ((a.validators+a.validators+a.validators)*8))).advancePC := by
    change (put s6 8 (get s6 8 <<< (3:Nat))).advancePC = _
    rw [x5,leftShift]
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := register ha h6 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 8) 61 60) rfl rfl rfl 8 (by decide) _ cpu6 [] (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  have b7 : s7.mem.read8 = s.mem.read8 := by rw [m6];exact b6
  have cpu7 : e.prog.evalInst (immOp .ADD 8 8 0x48) s7 = (put s7 8 (addr ((a.validators+a.validators+a.validators)*8+72))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x6];exact congrArg (fun w => (put s7 8 w).advancePC) ((BitVec.ofNat_add ((a.validators+a.validators+a.validators)*8) 72).symm)
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := register ha h7 (by decide)
    (op:=immOp .ADD 8 8 0x48) rfl rfl rfl 8 (by decide) _ cpu7 [] (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  have b8 : s8.mem.read8 = s.mem.read8 := by rw [m7];exact b7
  have cpu8 : e.prog.evalInst (.addSubImm .W64 .ADD (r 8) (r 8) 256 true) s8 = (put s8 8 (addr (need a))).advancePC := by
    change (put s8 8 (AddWithCarry64 (get s8 8) 1048576 false).1).advancePC = _
    rw [x7,addWithCarry64_false_res,← needEq']
    exact congrArg (fun w => (put s8 8 w).advancePC) (BitVec.ofNat_add ((a.validators+a.validators+a.validators)*8+72) 1048576).symm
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := register ha h8 (by decide)
    (op:=.addSubImm .W64 .ADD (r 8) (r 8) 256 true) rfl rfl rfl 8 (by decide) _ cpu8 [] (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have b9 : s9.mem.read8 = s.mem.read8 := by rw [m8];exact b8
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := readAt ha h9 (by decide) 9 2 0 (by decide) rfl
    (inRead ha h9 (scratchSpan he).fit (scratchSpan he).rd)
    (by rw [r8 2 (by decide) (by decide),r7 2 (by decide) (by decide),r6 2 (by decide) (by decide),r5 2 (by decide) (by decide),r4 2 (by decide) (by decide),r3 2 (by decide) (by decide),r2 2 (by decide) (by decide),r1 2 (by decide) (by decide),r0 2 (by decide) (by decide),g2];exact BitVec.add_zero _) (a.capacity) (by rw [b9];exact (read.read (Nat.zero_le _) (scratchSpan he).toInput).trans he.validators.sizeEq)
  have b10 : s10.mem.read8 = s.mem.read8 := by rw [m9];exact b9
  obtain ⟨s11,h11,p10,flags10,m10,r10⟩ := compareStep ha h10 (by decide) 9 8 rfl
  have b11 : s11.mem.read8 = s.mem.read8 := by rw [m10];exact b10
  obtain ⟨s12,h12,p11,m11,r11⟩ := branch ha h11 (by decide) (j:=78) .CC 268
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.capacity < need a)
    (by rw [flags10,subZero,x9,r9 8 (by decide) (by decide),x8,addrVal (workLt he),addrVal (sizeLt he)])
  have b12 : s12.mem.read8 = s.mem.read8 := by rw [m11];exact b11
  exact ⟨_,
    h12,
    (((((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8).join p9).join p10).join p11),
    b12,
    (by rw [r11 0, r10 0, r9 0 (by decide) (by decide), r8 0 (by decide) (by decide), r7 0 (by decide) (by decide), r6 0 (by decide) (by decide), r5 0 (by decide) (by decide), r4 0 (by decide) (by decide), r3 0 (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide) (by decide), r0 0 (by decide) (by decide), g0]),
    (by rw [r11 1, r10 1, r9 1 (by decide) (by decide), r8 1 (by decide) (by decide), r7 1 (by decide) (by decide), r6 1 (by decide) (by decide), r5 1 (by decide) (by decide), r4 1 (by decide) (by decide), r3 1 (by decide) (by decide), r2 1 (by decide) (by decide), r1 1 (by decide) (by decide), r0 1 (by decide) (by decide), g1]),
    (by rw [r11 3, r10 3, r9 3 (by decide) (by decide), r8 3 (by decide) (by decide), r7 3 (by decide) (by decide), r6 3 (by decide) (by decide), r5 3 (by decide) (by decide), r4 3 (by decide) (by decide), r3 3 (by decide) (by decide), r2 3 (by decide) (by decide), r1 3 (by decide) (by decide), r0 3 (by decide) (by decide), g3]),
    (by rw [r11 7, r10 7, r9 7 (by decide) (by decide), r8 7 (by decide) (by decide), r7 7 (by decide) (by decide), r6 7 (by decide) (by decide), r5 7 (by decide) (by decide), r4 7 (by decide) (by decide), x3]),
    (by rw [r11 10, r10 10, r9 10 (by decide) (by decide), r8 10 (by decide) (by decide), r7 10 (by decide) (by decide), r6 10 (by decide) (by decide), r5 10 (by decide) (by decide), r4 10 (by decide) (by decide), r3 10 (by decide) (by decide), x2])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
