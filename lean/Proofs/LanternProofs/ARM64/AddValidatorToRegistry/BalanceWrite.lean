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

def pathBalanceWriteLog (e : Env) (a : Args) : List Event := [
    ev e 52,
    ev e 53,
    ev e 54,
    ev e 55 (rd (a.amount) 8),
    ev e 56 (wr (bhEnd a) 8),
    ev e 57 (wr (vh a+24) 8)]

theorem runBalanceWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 52 s)
    (bank : Bank m a 6 s.mem.read8)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (g7 : get s 7 = addr (a.val))
    (g8 : get s 8 = addr (a.bal))
    (g11 : get s 11 = addr (a.count+1)) :
    ∃ t, Ready e 58 t ∧
      Segment e s t (pathBalanceWriteLog e a) ∧
      Bank m a 8 t.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.credentials) ∧
      get t 3 = addr (a.amount) ∧
      get t 4 = addr (vh a) ∧
      get t 5 = addr (a.count) ∧
      get t 7 = addr (a.val) ∧
      get t 11 = addr (a.count+1) := by
  let s0 := s
  have h0 : Ready e 52 s0 := h
  have b0 : Bank m a 6 s0.mem.read8 := bank
  have hs := bank.ok
  have cpu0 : e.prog.evalInst (.bitfield .W64 .UBFM (r 6) (r 5) 61 60) s0 = (put s0 6 (addr (a.count*8))).advancePC := by
    change (put s0 6 (get s0 5 <<< 3)).advancePC = _
    rw [g5];exact congrArg (fun w => (put s0 6 w).advancePC) (timesAddr _ 3)
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=.bitfield .W64 .UBFM (r 6) (r 5) 61 60) rfl rfl rfl 6 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : Bank m a 6 s1.mem.read8 := by rw [m0];exact b0
  have cpu1 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 0) (r 8) .LSL 0) s1 = (put s1 8 (addr (a.state+a.bal))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 0) (r 8)) s1 = _
    rw [addRegStep,r0 0 (by decide) (by decide),g0,r0 8 (by decide) (by decide),g8]
    exact congrArg (fun w => (put s1 8 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 0) (r 8) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : Bank m a 6 s2.mem.read8 := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 6) .LSL 0) s2 = (put s2 8 (addr (a.state+a.bal+a.count*8))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 8) (r 6)) s2 = _
    rw [addRegStep,x1,r1 6 (by decide) (by decide),x0]
    exact congrArg (fun w => (put s2 8 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 8) (r 6) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : Bank m a 6 s3.mem.read8 := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := readAt ha h3 (by decide) 6 3 0 (by decide) rfl
    (inRead ha h3 he.amountFit (fun _ hq => Or.inr (.inr (.inr hq)))) (by rw [r2 3 (by decide) (by decide),r1 3 (by decide) (by decide),r0 3 (by decide) (by decide),g3];exact plusAddr _ 0 _ rfl) (u64At m a.amount) (by exact b3.amount he)
  have b4 : Bank m a 6 s4.mem.read8 := by rw [m3];exact b3
  obtain ⟨s5,h5,p4,w4,r4⟩ := publish ha h4 (by decide) (balanceLoc he hs).fit (balanceLoc he hs).wr
    6 8 0 rfl (by rw [r3 8 (by decide) (by decide),x2];exact plusAddr _ 0 _ rfl) (v:=u64At m a.amount) (ComputeForkVersion.u64At_lt _ _) (by change get s4 6 = _;rw [x3])
  have b5 : Bank m a 7 s5.mem.read8 := b4.next he (by decide) w4
  obtain ⟨s6,h6,p5,w5,r5⟩ := publish ha h5 (by decide) (balCountLoc he).fit (balCountLoc he).wr
    11 4 24 rfl (by rw [r4 4,r3 4 (by decide) (by decide),r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),r0 4 (by decide) (by decide),g4];exact plusAddr _ 24 _ rfl) (v:=a.count+1) (by have := bounds he;omega) (by change get s5 11 = _;rw [r4 11,r3 11 (by decide) (by decide),r2 11 (by decide) (by decide),r1 11 (by decide) (by decide),r0 11 (by decide) (by decide),g11])
  have b6 : Bank m a 8 s6.mem.read8 := b5.next he (by decide) w5
  exact ⟨_,
    h6,
    (((((p0.join p1).join p2).join p3).join p4).join p5),
    b6,
    by rw [r5 0,r4 0,r3 0 (by decide) (by decide),r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0],
    by rw [r5 1,r4 1,r3 1 (by decide) (by decide),r2 1 (by decide) (by decide),r1 1 (by decide) (by decide),r0 1 (by decide) (by decide),g1],
    by rw [r5 2,r4 2,r3 2 (by decide) (by decide),r2 2 (by decide) (by decide),r1 2 (by decide) (by decide),r0 2 (by decide) (by decide),g2],
    by rw [r5 3,r4 3,r3 3 (by decide) (by decide),r2 3 (by decide) (by decide),r1 3 (by decide) (by decide),r0 3 (by decide) (by decide),g3],
    by rw [r5 4,r4 4,r3 4 (by decide) (by decide),r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),r0 4 (by decide) (by decide),g4],
    by rw [r5 5,r4 5,r3 5 (by decide) (by decide),r2 5 (by decide) (by decide),r1 5 (by decide) (by decide),r0 5 (by decide) (by decide),g5],
    by rw [r5 7,r4 7,r3 7 (by decide) (by decide),r2 7 (by decide) (by decide),r1 7 (by decide) (by decide),r0 7 (by decide) (by decide),g7],
    by rw [r5 11,r4 11,r3 11 (by decide) (by decide),r2 11 (by decide) (by decide),r1 11 (by decide) (by decide),r0 11 (by decide) (by decide),g11]⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
