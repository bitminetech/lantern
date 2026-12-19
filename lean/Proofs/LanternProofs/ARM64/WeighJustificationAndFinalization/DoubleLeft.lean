import LanternProofs.JustificationSpans
import LanternProofs.ARM64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.ARM64.WeighJustificationAndFinalization

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.WeighJustificationAndFinalization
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



open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def doubleleftLog (e : Env) (a : Args) : List Event := [
    ev e 0 (rd (a.prevPtr) 8),
    ev e 1,
    ev e 2,
    ev e 3]


theorem runDoubleLeft (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 0 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.totalPtr))
    (g2 : get s 2 = addr (a.prevPtr))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (if 2^64 ≤ (a.left.toNat+a.left.toNat) then 145 else 4) t ∧
      Segment e s t (doubleleftLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.totalPtr) ∧
      get t 2 = addr (a.left.toNat) ∧
      get t 3 = addr (a.currPtr) ∧
      get t 4 = addr (a.out) ∧
      get t 8 = addr ((a.left.toNat+a.left.toNat)) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : s0.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := readAt ha h0 (by decide) 2 2 0 (by decide) rfl
    (inRead ha h0 (prevSpan he).fit (prevSpan he).rd)
    (by rw [g2];apply plusAddr (y:=0);omega) (a.left.toNat) (by rw [b0,orig];exact he.left)
  have b1 : s1.mem.read8 = s.mem.read8 := by rw [m0]
  have cpu1 : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) s1 = (put s1 8 (addr (a.left.toNat))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) s1 = (put s1 8 (get s1 2)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s1.readReg64 .xzr = 0#64 from rfl]
    rw [mv,x0]
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = s.mem.read8 := by rw [m1];exact b1

  let ps := (AddWithCarry64 (get s2 8) (get s2 2) false).2
  let s3 := ((put s2 8 (addr ((a.left.toNat+a.left.toNat)))).setPState ps).advancePC
  have cpu : e.prog.evalInst (.addSubShift .W64 .ADDS (r 8) (r 8) (r 2) .LSL 0) s2 = s3 := by
    have z : get s2 8 + (get s2 2) = addr ((a.left.toNat+a.left.toNat)) := by
      rw [x1,r1 2 (by decide) (by decide),x0];exact plusAddr (a.left.toNat) (a.left.toNat) ((a.left.toNat+a.left.toNat)) (by rfl)
    unfold s3 ps
    rw [← z]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
  have r2 (k : Nat) (hk : k < 31) (ne : k ≠ 8) : get s3 k = get s2 k := by
    change get (put s2 8 _) k = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h3 : Ready e 3 s3 :=
    ⟨forward (s:=(put s2 8 (addr ((a.left.toNat+a.left.toNat)))).setPState ps) h2.pc,h2.running,h2.sp,
      fun k l r => (r2 k (by omega) (by omega)).trans (h2.saved k l r),h2.stable⟩
  have p2 := one ha h2 (by decide) (op:=.addSubShift .W64 .ADDS (r 8) (r 8) (r 2) .LSL 0) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have m2 : s3.mem.read8 = s2.mem.read8 := rfl
  have x2 : get s3 8 = addr ((a.left.toNat+a.left.toNat)) := by
    change get (put s2 8 _) 8 = _
    apply getPutSame
    decide
  have b3 : s3.mem.read8 = s.mem.read8 := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,m3,r3⟩ := branch ha h3 (by decide) (j:=145) .CS 568
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ (a.left.toNat+a.left.toNat))
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,x1,r1 2 (by decide) (by decide),x0,addrVal a.left.toNat_lt,decide_eq_true_eq])
  have b4 : s4.mem.read8 = s.mem.read8 := by rw [m3];exact b3
  exact ⟨_,
    h4,
    (((p0.join p1).join p2).join p3),
    b4,
    (by rw [r3 0, r2 0 (by decide) (by decide), r1 0 (by decide) (by decide), r0 0 (by decide) (by decide), g0]),
    (by rw [r3 1, r2 1 (by decide) (by decide), r1 1 (by decide) (by decide), r0 1 (by decide) (by decide), g1]),
    (by rw [r3 2, r2 2 (by decide) (by decide), r1 2 (by decide) (by decide), x0]),
    (by rw [r3 3, r2 3 (by decide) (by decide), r1 3 (by decide) (by decide), r0 3 (by decide) (by decide), g3]),
    (by rw [r3 4, r2 4 (by decide) (by decide), r1 4 (by decide) (by decide), r0 4 (by decide) (by decide), g4]),
    (by rw [r3 8, x2])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
