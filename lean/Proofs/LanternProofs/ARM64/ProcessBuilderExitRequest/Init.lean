import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.ARM64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.ProcessBuilderExitRequest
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
variable {pos acc : Nat}

def initLog (e : Env) (a : Args) : List Event := [
    ev e 0,
    ev e 1,
    ev e 2,
    ev e 3 (rd (field a) 8),
    ev e 4,
    ev e 5 (rd (field a+8) 8),
    ev e 6]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.init))
    (orig : s.mem.read8 = m)
    (h : Ready e 0 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e 7 t ∧
      Segment e s t (initLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.size-0) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a 0) ∧
      get t 6 = addr (0) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : s0.mem.read8 = s.mem.read8 := rfl
  have cpu0 : e.prog.evalInst (movZ 11 (if a.preset = .mainnet then 50424 else 10616)) s0 = (put s0 11 (addr ((IsActiveBuilder.buildersOffset a.preset) % 65536))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=movZ 11 (if a.preset = .mainnet then 50424 else 10616)) rfl rfl rfl 11 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : s1.mem.read8 = s.mem.read8 := by rw [m0]
  have cpu1 : e.prog.evalInst (.moveWide .W64 .MOVK (r 11) (if a.preset = .mainnet then 41 else 0) 16) s1 = (put s1 11 (addr (IsActiveBuilder.buildersOffset a.preset))).advancePC := by
    change (put s1 11 ((get s1 11 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x0];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.moveWide .W64 .MOVK (r 11) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 11 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = s.mem.read8 := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) s2 = (put s2 11 (addr (a.state+IsActiveBuilder.buildersOffset a.preset))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 11) (r 0) (r 11)) s2 = _
    rw [addRegStep,r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x1]
    exact congrArg (fun w => (put s2 11 w).advancePC) ((plusAddr _ _ _ rfl))
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) rfl rfl rfl 11 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : s3.mem.read8 = s.mem.read8 := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := readAt ha h3 (by decide) 5 11 0 (by decide) rfl
    (inRead ha h3 (fieldSpan he).fit (fieldSpan he).rd)
    (by rw [x2];exact plusAddr _ 0 _ rfl) (a.offset) (by rw [b3,orig];exact he.offset)
  have b4 : s4.mem.read8 = s.mem.read8 := by rw [m3];exact b3
  have cpu4 : e.prog.evalInst (.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) s4 = (put s4 5 (addr (a.state+a.offset))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) s4 = _
    rw [addRegStep,r3 0 (by decide) (by decide),r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x3]
    exact congrArg (fun w => (put s4 5 w).advancePC) ((plusAddr _ _ _ rfl))
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by decide)
    (op:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu4 [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have b5 : s5.mem.read8 = s.mem.read8 := by rw [m4];exact b4
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := readAt ha h5 (by decide) 3 11 8 (by decide) rfl
    (inRead ha h5 (sizeSpan he).fit (sizeSpan he).rd)
    (by rw [r4 11 (by decide) (by decide),r3 11 (by decide) (by decide),x2];exact plusAddr _ 8 _ rfl) (a.size) (by rw [b5,orig];exact he.size)
  have b6 : s6.mem.read8 = s.mem.read8 := by rw [m5];exact b5
  have cpu6 : e.prog.evalInst (movZ 6 0x0) s6 = (put s6 6 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := register ha h6 (by decide)
    (op:=movZ 6 0x0) rfl rfl rfl 6 (by decide) _ cpu6 [] (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  have b7 : s7.mem.read8 = s.mem.read8 := by rw [m6];exact b6
  exact ⟨_,
    h7,
    ((((((p0.join p1).join p2).join p3).join p4).join p5).join p6),
    b7,
    (by rw [r6 0 (by decide) (by decide), r5 0 (by decide) (by decide), r4 0 (by decide) (by decide), r3 0 (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide) (by decide), r0 0 (by decide) (by decide), g0]),
    (by rw [r6 1 (by decide) (by decide), r5 1 (by decide) (by decide), r4 1 (by decide) (by decide), r3 1 (by decide) (by decide), r2 1 (by decide) (by decide), r1 1 (by decide) (by decide), r0 1 (by decide) (by decide), g1]),
    (by rw [r6 2 (by decide) (by decide), r5 2 (by decide) (by decide), r4 2 (by decide) (by decide), r3 2 (by decide) (by decide), r2 2 (by decide) (by decide), r1 2 (by decide) (by decide), r0 2 (by decide) (by decide), g2]),
    (by rw [r6 3 (by decide) (by decide),x5];rfl),
    (by rw [r6 4 (by decide) (by decide), r5 4 (by decide) (by decide), r4 4 (by decide) (by decide), r3 4 (by decide) (by decide), r2 4 (by decide) (by decide), r1 4 (by decide) (by decide), r0 4 (by decide) (by decide), g4]),
    (by rw [r6 5 (by decide) (by decide),r5 5 (by decide) (by decide),x4];rfl),
    x6⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
