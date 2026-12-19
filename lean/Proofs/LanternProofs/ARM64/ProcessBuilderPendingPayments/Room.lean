import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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

variable {acc : Nat}
def roomLog (e : Env) (a : Args) : List Event := [
    ev e 0,
    ev e 1,
    ev e 2,
    ev e 3 (rd (header a) 8),
    ev e 4 (rd (header a+8) 8),
    ev e 5 (rd (header a+16) 8),
    ev e 6,
    ev e 7,
    ev e 8,
    ev e 9,
    ev e 10,
    ev e 11,
    ev e 12,
    ev e 13]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 0 s)
    (g0 : get s 0 = addr (a.state))
    (_g1 : get s 1 = addr (a.config))
    (g2 : get s 2 = addr (a.scratch))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e (if room a < 40*slots a then 94 else 14) t ∧
      Segment e s t (roomLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (used a) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 2 = addr (a.scratch) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : s0.mem.read8 = s.mem.read8 := rfl
  have cpu0 : e.prog.evalInst (movZ 11 (if a.preset = .mainnet then 55056 else 11544)) s0 = (put s0 11 (addr ((payOffset a.preset+112*slots a) % 65536))).advancePC := by
    rw [movZStep];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=movZ 11 (if a.preset = .mainnet then 55056 else 11544)) rfl rfl rfl 11 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : s1.mem.read8 = s.mem.read8 := by rw [m0]
  have cpu1 : e.prog.evalInst (.moveWide .W64 .MOVK (r 11) (if a.preset = .mainnet then 41 else 0) 16) s1 = (put s1 11 (addr (payOffset a.preset+112*slots a))).advancePC := by
    change (put s1 11 ((get s1 11 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x0];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.moveWide .W64 .MOVK (r 11) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 11 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = s.mem.read8 := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) s2 = (put s2 11 (addr (header a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 11) (r 0) (r 11)) s2 = _
    rw [addRegStep,r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x1]
    exact congrArg (fun w => (put s2 11 w).advancePC) (plusAddr (a.state) (payOffset a.preset+112*slots a) (header a) (by unfold header pay;omega))
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) rfl rfl rfl 11 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : s3.mem.read8 = s.mem.read8 := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := readAt ha h3 (by decide) 5 11 0 (by decide) rfl
    (inRead ha h3 (headerSpan he (off:=0) (by decide)).fit (headerSpan he (off:=0) (by decide)).rd)
    (by rw [x2];exact BitVec.add_zero _) (a.start) (by rw [b3,orig];exact he.start)
  have b4 : s4.mem.read8 = s.mem.read8 := by rw [m3];exact b3
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := readAt ha h4 (by decide) 6 11 8 (by decide) rfl
    (inRead ha h4 (headerSpan he (off:=8) (by decide)).fit (headerSpan he (off:=8) (by decide)).rd)
    (by rw [r3 11 (by decide) (by decide),x2];apply plusAddr (y:=8);omega) (a.count) (by rw [b4,orig];exact he.count)
  have b5 : s5.mem.read8 = s.mem.read8 := by rw [m4];exact b4
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := readAt ha h5 (by decide) 4 11 16 (by decide) rfl
    (inRead ha h5 (headerSpan he (off:=16) (by decide)).fit (headerSpan he (off:=16) (by decide)).rd)
    (by rw [r4 11 (by decide) (by decide),r3 11 (by decide) (by decide),x2];apply plusAddr (y:=16);omega) (a.stop) (by rw [b5,orig];exact he.stop)
  have b6 : s6.mem.read8 = s.mem.read8 := by rw [m5];exact b5
  have cpu6 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 6) 59 58) s6 = (put s6 8 (addr (32*(a.count)))).advancePC := by
    change (put s6 8 (get s6 6 <<< (5:Nat))).advancePC = _
    rw [r5 6 (by decide) (by decide),x4,leftShift,Nat.mul_comm]
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := register ha h6 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 6) 59 58) rfl rfl rfl 8 (by decide) _ cpu6 [] (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  have b7 : s7.mem.read8 = s.mem.read8 := by rw [m6];exact b6
  have cpu7 : e.prog.evalInst (.addSubShift .W64 .ADD (r 5) (r 5) (r 8) .LSL 0) s7 = (put s7 5 (addr (a.start+32*a.count))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 5) (r 5) (r 8)) s7 = _
    rw [addRegStep,r6 5 (by decide) (by decide),r5 5 (by decide) (by decide),r4 5 (by decide) (by decide),x3,x6]
    exact congrArg (fun w => (put s7 5 w).advancePC) (plusAddr (a.start) (32*(a.count)) (a.start+32*a.count) (by omega))
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := register ha h7 (by decide)
    (op:=.addSubShift .W64 .ADD (r 5) (r 5) (r 8) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu7 [] (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  have b8 : s8.mem.read8 = s.mem.read8 := by rw [m7];exact b7
  have cpu8 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 6) 61 60) s8 = (put s8 8 (addr (8*(a.count)))).advancePC := by
    change (put s8 8 (get s8 6 <<< (3:Nat))).advancePC = _
    rw [r7 6 (by decide) (by decide),r6 6 (by decide) (by decide),r5 6 (by decide) (by decide),x4,leftShift,Nat.mul_comm]
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := register ha h8 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 6) 61 60) rfl rfl rfl 8 (by decide) _ cpu8 [] (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have b9 : s9.mem.read8 = s.mem.read8 := by rw [m8];exact b8
  have cpu9 : e.prog.evalInst (.addSubShift .W64 .ADD (r 5) (r 5) (r 8) .LSL 0) s9 = (put s9 5 (addr (used a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 5) (r 5) (r 8)) s9 = _
    rw [addRegStep,r8 5 (by decide) (by decide),x7,x8]
    exact congrArg (fun w => (put s9 5 w).advancePC) (plusAddr (a.start+32*a.count) (8*(a.count)) (used a) (by unfold used;omega))
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := register ha h9 (by decide)
    (op:=.addSubShift .W64 .ADD (r 5) (r 5) (r 8) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu9 [] (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  have b10 : s10.mem.read8 = s.mem.read8 := by rw [m9];exact b9
  have cpu10 : e.prog.evalInst (.addSubShift .W64 .SUB (r 4) (r 4) (r 5) .LSL 0) s10 = (put s10 4 (addr (room a))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 4) (r 4) (r 5)) s10 = _
    rw [subRegStep,r9 4 (by decide) (by decide),r8 4 (by decide) (by decide),r7 4 (by decide) (by decide),r6 4 (by decide) (by decide),x5,x9,addrDiff he.live];rfl
  obtain ⟨s11,h11,p10,x10,r10,m10⟩ := register ha h10 (by decide)
    (op:=.addSubShift .W64 .SUB (r 4) (r 4) (r 5) .LSL 0) rfl rfl rfl 4 (by decide) _ cpu10 [] (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩)
  have b11 : s11.mem.read8 = s.mem.read8 := by rw [m10];exact b10
  have cpu11 : e.prog.evalInst (movZ 8 (if a.preset = .mainnet then 1280 else 320)) s11 = (put s11 8 (addr (40*slots a))).advancePC := by
    rw [movZStep];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide)
    (op:=movZ 8 (if a.preset = .mainnet then 1280 else 320)) rfl rfl rfl 8 (by decide) _ cpu11 [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  have b12 : s12.mem.read8 = s.mem.read8 := by rw [m11];exact b11
  obtain ⟨s13,h13,p12,flags12,m12,r12⟩ := compareStep ha h12 (by decide) 4 8 rfl
  have b13 : s13.mem.read8 = s.mem.read8 := by rw [m12];exact b12
  obtain ⟨s14,h14,p13,m13,r13⟩ := branch ha h13 (by decide) (j:=94) .CC 324
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (room a < 40*slots a)
    (by rw [flags12,subZero,r11 4 (by decide) (by decide),x10,x11,addrVal (roomLt he),addrVal (slotsLt a)])
  have b14 : s14.mem.read8 = s.mem.read8 := by rw [m13];exact b13
  exact ⟨_,
    h14,
    (((((((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8).join p9).join p10).join p11).join p12).join p13),
    b14,
    (by rw [r13 0, r12 0, r11 0 (by decide) (by decide), r10 0 (by decide) (by decide), r9 0 (by decide) (by decide), r8 0 (by decide) (by decide), r7 0 (by decide) (by decide), r6 0 (by decide) (by decide), r5 0 (by decide) (by decide), r4 0 (by decide) (by decide), r3 0 (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide) (by decide), r0 0 (by decide) (by decide), g0]),
    (by rw [r13 3, r12 3, r11 3 (by decide) (by decide), r10 3 (by decide) (by decide), r9 3 (by decide) (by decide), r8 3 (by decide) (by decide), r7 3 (by decide) (by decide), r6 3 (by decide) (by decide), r5 3 (by decide) (by decide), r4 3 (by decide) (by decide), r3 3 (by decide) (by decide), r2 3 (by decide) (by decide), r1 3 (by decide) (by decide), r0 3 (by decide) (by decide), g3]),
    (by rw [r13 5, r12 5, r11 5 (by decide) (by decide), r10 5 (by decide) (by decide), x9]),
    (by rw [r13 6, r12 6, r11 6 (by decide) (by decide), r10 6 (by decide) (by decide), r9 6 (by decide) (by decide), r8 6 (by decide) (by decide), r7 6 (by decide) (by decide), r6 6 (by decide) (by decide), r5 6 (by decide) (by decide), x4]),
    (by rw [r13 11, r12 11, r11 11 (by decide) (by decide), r10 11 (by decide) (by decide), r9 11 (by decide) (by decide), r8 11 (by decide) (by decide), r7 11 (by decide) (by decide), r6 11 (by decide) (by decide), r5 11 (by decide) (by decide), r4 11 (by decide) (by decide), r3 11 (by decide) (by decide), x2]),
    (by rw [r13 2, r12 2, r11 2 (by decide) (by decide), r10 2 (by decide) (by decide), r9 2 (by decide) (by decide), r8 2 (by decide) (by decide), r7 2 (by decide) (by decide), r6 2 (by decide) (by decide), r5 2 (by decide) (by decide), r4 2 (by decide) (by decide), r3 2 (by decide) (by decide), r2 2 (by decide) (by decide), r1 2 (by decide) (by decide), r0 2 (by decide) (by decide), g2])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
