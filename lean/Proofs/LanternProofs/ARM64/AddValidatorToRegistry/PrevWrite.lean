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

def pathPrevWriteLog (e : Env) (a : Args) : List Event := [
    ev e 39,
    ev e 40,
    ev e 41 (wr (previousEnd a) 1),
    ev e 42 (wr (ph a+8) 8)]

theorem runPrevWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 39 s)
    (bank : Bank m a 0 s.mem.read8)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (g7 : get s 7 = addr (a.val))
    (g8 : get s 8 = addr (a.bal))
    (g9 : get s 9 = addr (ph a))
    (g10 : get s 10 = addr (a.prev))
    (g11 : get s 11 = addr (a.count+1))
    (g12 : get s 12 = addr (a.curr))
    (g13 : get s 13 = addr (a.scores)) :
    ∃ t, Ready e 43 t ∧
      Segment e s t (pathPrevWriteLog e a) ∧
      Bank m a 2 t.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.credentials) ∧
      get t 3 = addr (a.amount) ∧
      get t 4 = addr (vh a) ∧
      get t 5 = addr (a.count) ∧
      get t 7 = addr (a.val) ∧
      get t 8 = addr (a.bal) ∧
      get t 9 = addr (ph a) ∧
      get t 11 = addr (a.count+1) ∧
      get t 12 = addr (a.curr) ∧
      get t 13 = addr (a.scores) := by
  let s0 := s
  have h0 : Ready e 39 s0 := h
  have b0 : Bank m a 0 s0.mem.read8 := bank
  have hs := bank.ok
  have hf := bank.start (by decide)
  have cpu0 : e.prog.evalInst (.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) s0 = (put s0 10 (addr (a.state+a.prev))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 10) (r 0) (r 10)) s0 = _
    rw [addRegStep,g0,g10]
    exact congrArg (fun w => (put s0 10 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) rfl rfl rfl 10 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : Bank m a 0 s1.mem.read8 := by rw [m0];exact b0
  have cpu1 : e.prog.evalInst (.addSubShift .W64 .ADD (r 10) (r 10) (r 5) .LSL 0) s1 = (put s1 10 (addr (a.state+a.prev+a.count))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 10) (r 10) (r 5)) s1 = _
    rw [addRegStep,x0,r0 5 (by decide) (by decide),g5]
    exact congrArg (fun w => (put s1 10 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.addSubShift .W64 .ADD (r 10) (r 10) (r 5) .LSL 0) rfl rfl rfl 10 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : Bank m a 0 s2.mem.read8 := by rw [m1];exact b1
  obtain ⟨s3,h3,p2,w2,r2⟩ := zeroByte ha h2 (by decide) (previousLoc he hs hf) 10 rfl (by rw [x1];rfl)
  have b3 : Bank m a 1 s3.mem.read8 := b2.next he (by decide) w2
  obtain ⟨s4,h4,p3,w3,r3⟩ := publish ha h3 (by decide) (prevCountLoc he hf).fit (prevCountLoc he hf).wr
    11 9 8 rfl (by rw [r2 9,r1 9 (by decide) (by decide),r0 9 (by decide) (by decide),g9];exact plusAddr _ 8 _ rfl) (v:=a.count+1) (by have := bounds he;omega) (by change get s3 11 = _;rw [r2 11,r1 11 (by decide) (by decide),r0 11 (by decide) (by decide),g11])
  have b4 : Bank m a 2 s4.mem.read8 := b3.next he (by decide) w3
  exact ⟨_,
    h4,
    (((p0.join p1).join p2).join p3),
    b4,
    by rw [r3 0,r2 0,r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0],
    by rw [r3 1,r2 1,r1 1 (by decide) (by decide),r0 1 (by decide) (by decide),g1],
    by rw [r3 2,r2 2,r1 2 (by decide) (by decide),r0 2 (by decide) (by decide),g2],
    by rw [r3 3,r2 3,r1 3 (by decide) (by decide),r0 3 (by decide) (by decide),g3],
    by rw [r3 4,r2 4,r1 4 (by decide) (by decide),r0 4 (by decide) (by decide),g4],
    by rw [r3 5,r2 5,r1 5 (by decide) (by decide),r0 5 (by decide) (by decide),g5],
    by rw [r3 7,r2 7,r1 7 (by decide) (by decide),r0 7 (by decide) (by decide),g7],
    by rw [r3 8,r2 8,r1 8 (by decide) (by decide),r0 8 (by decide) (by decide),g8],
    by rw [r3 9,r2 9,r1 9 (by decide) (by decide),r0 9 (by decide) (by decide),g9],
    by rw [r3 11,r2 11,r1 11 (by decide) (by decide),r0 11 (by decide) (by decide),g11],
    by rw [r3 12,r2 12,r1 12 (by decide) (by decide),r0 12 (by decide) (by decide),g12],
    by rw [r3 13,r2 13,r1 13 (by decide) (by decide),r0 13 (by decide) (by decide),g13]⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
