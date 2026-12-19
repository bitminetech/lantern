import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def roomLog (e : Env) (a : Args) : List Event := [
    ev e 0,
    ev e 1,
    ev e 2,
    ev e 3 (rd (field a+8) 8),
    ev e 4,
    ev e 5,
    ev e 6 (rd (a.out) 8),
    ev e 7,
    ev e 8]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8)
    (h : Ready e 0 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.bitPtr))
    (g2 : get s 2 = addr (a.epochPtr))
    (g3 : get s 3 = addr (a.scratch))
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (if a.room < extent a then 61 else 9) t ∧
      Segment e s t (roomLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.bitPtr) ∧
      get t 2 = addr (a.epochPtr) ∧
      get t 3 = addr (a.scratch) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 9 = addr (field a) ∧
      get t 8 = addr (extent a) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : s0.mem.read8 = s.mem.read8 := rfl
  have cpu0 : e.prog.evalInst (movZ 9 (if a.preset = .mainnet then 296 else 4392)) s0 = (put s0 9 (addr (if a.preset = .mainnet then 0x128 else 0x1128))).advancePC := by
    rw [movZStep];cases a.preset <;> rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=movZ 9 (if a.preset = .mainnet then 296 else 4392)) rfl rfl rfl 9 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : s1.mem.read8 = s.mem.read8 := by rw [m0]
  have cpu1 : e.prog.evalInst (.moveWide .W64 .MOVK (r 9) (if a.preset = .mainnet then 8 else 0) 16) s1 = (put s1 9 (addr (validatorsOffset a.preset))).advancePC := by
    change (put s1 9 ((get s1 9 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 8 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x0];cases a.preset <;> rfl
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.moveWide .W64 .MOVK (r 9) (if a.preset = .mainnet then 8 else 0) 16) rfl rfl rfl 9 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = s.mem.read8 := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (.addSubShift .W64 .ADD (r 9) (r 0) (r 9) .LSL 0) s2 = (put s2 9 (addr (field a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 9) (r 0) (r 9)) s2 = _
    rw [addRegStep,r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x1]
    exact congrArg (fun w => (put s2 9 w).advancePC) ((BitVec.ofNat_add (a.state) (validatorsOffset a.preset)).symm)
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=.addSubShift .W64 .ADD (r 9) (r 0) (r 9) .LSL 0) rfl rfl rfl 9 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : s3.mem.read8 = s.mem.read8 := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := readAt ha h3 (by decide) 5 9 8 (by decide) rfl
    (inRead ha h3 (fieldSpan he (off:=8) (by decide) (by decide)).fit (fieldSpan he (off:=8) (by decide) (by decide)).rd)
    (by rw [x2];exact (BitVec.ofNat_add (field a) 8).symm) (a.validators) (by rw [b3];exact (read.read he (fieldSpan he (off:=8) (by decide) (by decide)).toInput).trans he.length)
  have b4 : s4.mem.read8 = s.mem.read8 := by rw [m3];exact b3
  have cpu4 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 5) 61 60) s4 = (put s4 8 (addr (a.validators*8))).advancePC := by
    change (put s4 8 (get s4 5 <<< (3:Nat))).advancePC = _
    rw [x3,leftShift]
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 5) 61 60) rfl rfl rfl 8 (by decide) _ cpu4 [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have b5 : s5.mem.read8 = s.mem.read8 := by rw [m4];exact b4
  have cpu5 : e.prog.evalInst (immOp .ADD 8 8 0x18) s5 = (put s5 8 (addr (extent a))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x4];exact congrArg (fun w => (put s5 8 w).advancePC) ((BitVec.ofNat_add (a.validators*8) 24).symm)
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := register ha h5 (by decide)
    (op:=immOp .ADD 8 8 0x18) rfl rfl rfl 8 (by decide) _ cpu5 [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  have b6 : s6.mem.read8 = s.mem.read8 := by rw [m5];exact b5
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := readAt ha h6 (by decide) 10 4 0 (by decide) rfl
    (inRead ha h6 (roomSpan he).fit (roomSpan he).rd)
    (by rw [r5 4 (by decide) (by decide),r4 4 (by decide) (by decide),r3 4 (by decide) (by decide),r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),r0 4 (by decide) (by decide),g4];exact BitVec.add_zero _) (a.room) (by rw [b6];exact (read.read he (roomSpan he).toInput).trans he.outSize)
  have b7 : s7.mem.read8 = s.mem.read8 := by rw [m6];exact b6
  obtain ⟨s8,h8,p7,flags7,m7,r7⟩ := compareStep ha h7 (by decide) 10 8 rfl
  have b8 : s8.mem.read8 = s.mem.read8 := by rw [m7];exact b7
  obtain ⟨s9,h9,p8,m8,r8⟩ := branch ha h8 (by decide) (j:=61) .CC 212
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.room < extent a)
    (by rw [flags7,subZero,x6,r6 8 (by decide) (by decide),x5,addrVal he.roomLt,addrVal (show extent a < 2^64 by have := sizeLt he;unfold need at this;omega)])
  have b9 : s9.mem.read8 = s.mem.read8 := by rw [m8];exact b8
  exact ⟨_,
    h9,
    ((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8),
    b9,
    (by rw [r8 0, r7 0, r6 0 (by decide) (by decide), r5 0 (by decide) (by decide), r4 0 (by decide) (by decide), r3 0 (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide) (by decide), r0 0 (by decide) (by decide), g0]),
    (by rw [r8 1, r7 1, r6 1 (by decide) (by decide), r5 1 (by decide) (by decide), r4 1 (by decide) (by decide), r3 1 (by decide) (by decide), r2 1 (by decide) (by decide), r1 1 (by decide) (by decide), r0 1 (by decide) (by decide), g1]),
    (by rw [r8 2, r7 2, r6 2 (by decide) (by decide), r5 2 (by decide) (by decide), r4 2 (by decide) (by decide), r3 2 (by decide) (by decide), r2 2 (by decide) (by decide), r1 2 (by decide) (by decide), r0 2 (by decide) (by decide), g2]),
    (by rw [r8 3, r7 3, r6 3 (by decide) (by decide), r5 3 (by decide) (by decide), r4 3 (by decide) (by decide), r3 3 (by decide) (by decide), r2 3 (by decide) (by decide), r1 3 (by decide) (by decide), r0 3 (by decide) (by decide), g3]),
    (by rw [r8 4, r7 4, r6 4 (by decide) (by decide), r5 4 (by decide) (by decide), r4 4 (by decide) (by decide), r3 4 (by decide) (by decide), r2 4 (by decide) (by decide), r1 4 (by decide) (by decide), r0 4 (by decide) (by decide), g4]),
    (by rw [r8 5, r7 5, r6 5 (by decide) (by decide), r5 5 (by decide) (by decide), r4 5 (by decide) (by decide), x3]),
    (by rw [r8 9, r7 9, r6 9 (by decide) (by decide), r5 9 (by decide) (by decide), r4 9 (by decide) (by decide), r3 9 (by decide) (by decide), x2]),
    (by rw [r8 8, r7 8, r6 8 (by decide) (by decide), x5])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
