import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.ProcessPendingConsolidations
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

variable {xs : Array UInt64}
variable {j : Nat}
def initLog (e : Env) (a : Args) : List Event := [
    ev e 0 (rd (a.state+48) 8),
    ev e 1,
    ev e 2,
    ev e 3,
    ev e 4,
    ev e 5,
    ev e 6 (rd (queueField a) 8),
    ev e 7,
    ev e 8 (rd (queueField a+8) 8),
    ev e 9,
    ev e 10,
    ev e 11]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 xs)
    (h : Ready e 0 s)
    (g0 : get s 0 = addr (a.state))
    (_g1 : get s 1 = addr (a.config))
    (_g2 : get s 2 = addr (a.scratch))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 12 t ∧
      Segment e s t (initLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a 0) ∧
      get t 2 = addr (a.count) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : s0.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := readAt ha h0 (by decide) 4 0 48 (by decide) rfl
    (inRead ha h0 (slotSpan he).fit (slotSpan he).rd)
    (by rw [g0];exact (BitVec.ofNat_add (a.state) 48).symm) (a.slot.toNat) (by rw [b0];exact (read.read (slotSpan he).toInput).trans he.validators.slotEq)
  have b1 : s1.mem.read8 = s.mem.read8 := by rw [m0]
  have cpu1 : e.prog.evalInst (.bitfield .W64 .UBFM (r 4) (r 4) (GetIndexForNewBuilder.log2SlotsPerEpoch a.mode.preset) 63) s1 = (put s1 4 (addr (current a))).advancePC := by
    rw [shiftSlot,x0,slotShift]
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.bitfield .W64 .UBFM (r 4) (r 4) (GetIndexForNewBuilder.log2SlotsPerEpoch a.mode.preset) 63) rfl rfl rfl 4 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = s.mem.read8 := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (immOp .ADD 4 4 0x1) s2 = (put s2 4 (addr (following a))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x1];exact congrArg (fun w => (put s2 4 w).advancePC) ((BitVec.ofNat_add (current a) 1).symm)
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=immOp .ADD 4 4 0x1) rfl rfl rfl 4 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : s3.mem.read8 = s.mem.read8 := by rw [m2];exact b2
  have cpu3 : e.prog.evalInst (movZ 11 (match a.mode with | .mainnet => 49880 | .mainnetG => 49896 | .minimal => 10456 | .minimalG => 10472)) s3 = (put s3 11 (addr (queueOffset a.mode % 65536))).advancePC := by
    rw [movZStep];generalize a.mode = pr;cases pr <;> rfl
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := register ha h3 (by decide)
    (op:=movZ 11 (match a.mode with | .mainnet => 49880 | .mainnetG => 49896 | .minimal => 10456 | .minimalG => 10472)) rfl rfl rfl 11 (by decide) _ cpu3 [] (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  have b4 : s4.mem.read8 = s.mem.read8 := by rw [m3];exact b3
  have cpu4 : e.prog.evalInst (.moveWide .W64 .MOVK (r 11) (if a.mode.preset = .mainnet then 41 else 0) 16) s4 = (put s4 11 (addr (queueOffset a.mode))).advancePC := by
    change (put s4 11 ((get s4 11 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.mode.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x3];generalize a.mode = pr;cases pr <;> rfl
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by decide)
    (op:=.moveWide .W64 .MOVK (r 11) (if a.mode.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 11 (by decide) _ cpu4 [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have b5 : s5.mem.read8 = s.mem.read8 := by rw [m4];exact b4
  have cpu5 : e.prog.evalInst (.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) s5 = (put s5 11 (addr (queueField a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 11) (r 0) (r 11)) s5 = _
    rw [addRegStep,r4 0 (by decide) (by decide),r3 0 (by decide) (by decide),r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x4]
    exact congrArg (fun w => (put s5 11 w).advancePC) ((BitVec.ofNat_add (a.state) (queueOffset a.mode)).symm)
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := register ha h5 (by decide)
    (op:=.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) rfl rfl rfl 11 (by decide) _ cpu5 [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  have b6 : s6.mem.read8 = s.mem.read8 := by rw [m5];exact b5
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := readAt ha h6 (by decide) 1 11 0 (by decide) rfl
    (inRead ha h6 (queueSpan he (off:=0) (by decide)).fit (queueSpan he (off:=0) (by decide)).rd)
    (by rw [x5];exact BitVec.add_zero _) (a.pending) (by rw [b6];exact (read.read (queueSpan he (off:=0) (by decide)).toInput).trans he.pendingOffset)
  have b7 : s7.mem.read8 = s.mem.read8 := by rw [m6];exact b6
  have cpu7 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s7 = (put s7 1 (addr (ticket a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s7 = _
    rw [addRegStep,r6 0 (by decide) (by decide),r5 0 (by decide) (by decide),r4 0 (by decide) (by decide),r3 0 (by decide) (by decide),r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x6]
    exact congrArg (fun w => (put s7 1 w).advancePC) ((BitVec.ofNat_add (a.state) (a.pending)).symm)
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := register ha h7 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu7 [] (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  have b8 : s8.mem.read8 = s.mem.read8 := by rw [m7];exact b7
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := readAt ha h8 (by decide) 2 11 8 (by decide) rfl
    (inRead ha h8 (queueSpan he (off:=8) (by decide)).fit (queueSpan he (off:=8) (by decide)).rd)
    (by rw [r7 11 (by decide) (by decide),r6 11 (by decide) (by decide),x5];exact (BitVec.ofNat_add (queueField a) 8).symm) (a.count) (by rw [b8];exact (read.read (queueSpan he (off:=8) (by decide)).toInput).trans he.pendingCount)
  have b9 : s9.mem.read8 = s.mem.read8 := by rw [m8];exact b8
  have cpu9 : e.prog.evalInst (movZ 10 (if a.mode.preset = .mainnet then 296 else 4392)) s9 = (put s9 10 (addr (validatorsOffset a.mode % 65536))).advancePC := by
    rw [movZStep];generalize a.mode = pr;cases pr <;> rfl
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := register ha h9 (by decide)
    (op:=movZ 10 (if a.mode.preset = .mainnet then 296 else 4392)) rfl rfl rfl 10 (by decide) _ cpu9 [] (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  have b10 : s10.mem.read8 = s.mem.read8 := by rw [m9];exact b9
  have cpu10 : e.prog.evalInst (.moveWide .W64 .MOVK (r 10) (if a.mode.preset = .mainnet then 8 else 0) 16) s10 = (put s10 10 (addr (validatorsOffset a.mode))).advancePC := by
    change (put s10 10 ((get s10 10 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.mode.preset = .mainnet then 8 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x9];generalize a.mode = pr;cases pr <;> rfl
  obtain ⟨s11,h11,p10,x10,r10,m10⟩ := register ha h10 (by decide)
    (op:=.moveWide .W64 .MOVK (r 10) (if a.mode.preset = .mainnet then 8 else 0) 16) rfl rfl rfl 10 (by decide) _ cpu10 [] (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩)
  have b11 : s11.mem.read8 = s.mem.read8 := by rw [m10];exact b10
  have cpu11 : e.prog.evalInst (.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) s11 = (put s11 10 (addr (field a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 10) (r 0) (r 10)) s11 = _
    rw [addRegStep,r10 0 (by decide) (by decide),r9 0 (by decide) (by decide),r8 0 (by decide) (by decide),r7 0 (by decide) (by decide),r6 0 (by decide) (by decide),r5 0 (by decide) (by decide),r4 0 (by decide) (by decide),r3 0 (by decide) (by decide),r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x10]
    exact congrArg (fun w => (put s11 10 w).advancePC) ((BitVec.ofNat_add (a.state) (validatorsOffset a.mode)).symm)
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide)
    (op:=.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) rfl rfl rfl 10 (by decide) _ cpu11 [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  have b12 : s12.mem.read8 = s.mem.read8 := by rw [m11];exact b11
  exact ⟨_,
    h12,
    (((((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8).join p9).join p10).join p11),
    b12,
    (by rw [r11 0 (by decide) (by decide), r10 0 (by decide) (by decide), r9 0 (by decide) (by decide), r8 0 (by decide) (by decide), r7 0 (by decide) (by decide), r6 0 (by decide) (by decide), r5 0 (by decide) (by decide), r4 0 (by decide) (by decide), r3 0 (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide) (by decide), r0 0 (by decide) (by decide), g0]),
    (by rw [r11 1 (by decide) (by decide), r10 1 (by decide) (by decide), r9 1 (by decide) (by decide), r8 1 (by decide) (by decide), x7]),
    (by rw [r11 2 (by decide) (by decide), r10 2 (by decide) (by decide), r9 2 (by decide) (by decide), x8]),
    (by rw [r11 3 (by decide) (by decide), r10 3 (by decide) (by decide), r9 3 (by decide) (by decide), r8 3 (by decide) (by decide), r7 3 (by decide) (by decide), r6 3 (by decide) (by decide), r5 3 (by decide) (by decide), r4 3 (by decide) (by decide), r3 3 (by decide) (by decide), r2 3 (by decide) (by decide), r1 3 (by decide) (by decide), r0 3 (by decide) (by decide), g3]),
    (by rw [r11 4 (by decide) (by decide), r10 4 (by decide) (by decide), r9 4 (by decide) (by decide), r8 4 (by decide) (by decide), r7 4 (by decide) (by decide), r6 4 (by decide) (by decide), r5 4 (by decide) (by decide), r4 4 (by decide) (by decide), r3 4 (by decide) (by decide), x2]),
    (by rw [r11 11 (by decide) (by decide), r10 11 (by decide) (by decide), r9 11 (by decide) (by decide), r8 11 (by decide) (by decide), r7 11 (by decide) (by decide), r6 11 (by decide) (by decide), x5]),
    x11⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
