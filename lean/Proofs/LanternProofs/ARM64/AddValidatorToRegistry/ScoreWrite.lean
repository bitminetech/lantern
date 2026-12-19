import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ARM64.AddValidatorToRegistry.Octet

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

open Lantern.Reference.ForkDataRoot (Wrote)

def pathScoreWriteLog (e : Env) (a : Args) : List Event := [
    ev e 47,
    ev e 48,
    ev e 49,
    ev e 50 (wr (scoreEnd a) 8),
    ev e 51 (wr (ph a+168) 8)]

theorem runScoreWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 47 s)
    (bank : Bank m a 4 s.mem.read8)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (g7 : get s 7 = addr (a.val))
    (g8 : get s 8 = addr (a.bal))
    (g9 : get s 9 = addr (ph a))
    (g11 : get s 11 = addr (a.count+1))
    (g13 : get s 13 = addr (a.scores)) :
    ∃ t, Ready e 52 t ∧
      Segment e s t (pathScoreWriteLog e a) ∧
      Bank m a 6 t.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.credentials) ∧
      get t 3 = addr (a.amount) ∧
      get t 4 = addr (vh a) ∧
      get t 5 = addr (a.count) ∧
      get t 7 = addr (a.val) ∧
      get t 8 = addr (a.bal) ∧
      get t 11 = addr (a.count+1) := by
  let s0 := s
  have h0 : Ready e 47 s0 := h
  have b0 : Bank m a 4 s0.mem.read8 := bank
  have hs := bank.ok
  have hf := bank.start (by decide)
  have cpu0 : e.prog.evalInst (.bitfield .W64 .UBFM (r 6) (r 5) 61 60) s0 = (put s0 6 (addr (a.count*8))).advancePC := by
    change (put s0 6 (get s0 5 <<< 3)).advancePC = _
    rw [g5];exact congrArg (fun w => (put s0 6 w).advancePC) (timesAddr _ 3)
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=.bitfield .W64 .UBFM (r 6) (r 5) 61 60) rfl rfl rfl 6 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : Bank m a 4 s1.mem.read8 := by rw [m0];exact b0
  have cpu1 : e.prog.evalInst (.addSubShift .W64 .ADD (r 13) (r 0) (r 13) .LSL 0) s1 = (put s1 13 (addr (a.state+a.scores))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 13) (r 0) (r 13)) s1 = _
    rw [addRegStep,r0 0 (by decide) (by decide),g0,r0 13 (by decide) (by decide),g13]
    exact congrArg (fun w => (put s1 13 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.addSubShift .W64 .ADD (r 13) (r 0) (r 13) .LSL 0) rfl rfl rfl 13 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : Bank m a 4 s2.mem.read8 := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (.addSubShift .W64 .ADD (r 13) (r 13) (r 6) .LSL 0) s2 = (put s2 13 (addr (a.state+a.scores+a.count*8))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 13) (r 13) (r 6)) s2 = _
    rw [addRegStep,x1,r1 6 (by decide) (by decide),x0]
    exact congrArg (fun w => (put s2 13 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=.addSubShift .W64 .ADD (r 13) (r 13) (r 6) .LSL 0) rfl rfl rfl 13 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : Bank m a 4 s3.mem.read8 := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,w3,r3⟩ := publish ha h3 (by decide) (inactivityLoc he hs hf).fit (inactivityLoc he hs hf).wr
    31 13 0 rfl (by rw [x2];exact plusAddr _ 0 _ rfl) (v:=0) (by decide) rfl
  have b4 : Bank m a 5 s4.mem.read8 := b3.next he (by decide) w3
  obtain ⟨s5,h5,p4,w4,r4⟩ := publish ha h4 (by decide) (scoreCountLoc he hf).fit (scoreCountLoc he hf).wr
    11 9 168 rfl (by rw [r3 9,r2 9 (by decide) (by decide),r1 9 (by decide) (by decide),r0 9 (by decide) (by decide),g9];exact plusAddr _ 168 _ rfl) (v:=a.count+1) (by have := bounds he;omega) (by change get s4 11 = _;rw [r3 11,r2 11 (by decide) (by decide),r1 11 (by decide) (by decide),r0 11 (by decide) (by decide),g11])
  have b5 : Bank m a 6 s5.mem.read8 := b4.next he (by decide) w4
  exact ⟨_,
    h5,
    ((((p0.join p1).join p2).join p3).join p4),
    b5,
    by rw [r4 0,r3 0,r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0],
    by rw [r4 1,r3 1,r2 1 (by decide) (by decide),r1 1 (by decide) (by decide),r0 1 (by decide) (by decide),g1],
    by rw [r4 2,r3 2,r2 2 (by decide) (by decide),r1 2 (by decide) (by decide),r0 2 (by decide) (by decide),g2],
    by rw [r4 3,r3 3,r2 3 (by decide) (by decide),r1 3 (by decide) (by decide),r0 3 (by decide) (by decide),g3],
    by rw [r4 4,r3 4,r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),r0 4 (by decide) (by decide),g4],
    by rw [r4 5,r3 5,r2 5 (by decide) (by decide),r1 5 (by decide) (by decide),r0 5 (by decide) (by decide),g5],
    by rw [r4 7,r3 7,r2 7 (by decide) (by decide),r1 7 (by decide) (by decide),r0 7 (by decide) (by decide),g7],
    by rw [r4 8,r3 8,r2 8 (by decide) (by decide),r1 8 (by decide) (by decide),r0 8 (by decide) (by decide),g8],
    by rw [r4 11,r3 11,r2 11 (by decide) (by decide),r1 11 (by decide) (by decide),r0 11 (by decide) (by decide),g11]⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
