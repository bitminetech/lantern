import LanternProofs.UpgradeBid
import LanternProofs.ARM64.UpgradeBid.Basic

namespace Lantern.Proofs.ARM64.UpgradeBid

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.UpgradeBid hiding field
open Lantern.Proofs.UpgradeBid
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


def log0 (e : Env) (a : Args) := [
    ev e 0,
    ev e 1,
    ev e 2,
    ev e 3 (rd (a.pre + descriptor a.preset) 8),
    ev e 4,
    ev e 5,
    ev e 6 (wr (a.bid+0*8) 8)]

theorem run0 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 0 s) (bank : Copied m a 0 s.mem.read8)
    (g0 : get s 0 = addr (a.pre))
    (g2 : get s 2 = addr (a.bid)) :
    ∃ t, Ready e 7 t ∧
      Segment e s t (log0 e a) ∧
      Copied m a 1 t.mem.read8 ∧
      get t 0 = addr (a.pre) ∧
      get t 2 = addr (a.bid) ∧
      get t 1 = addr (header a) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : Copied m a 0 s0.mem.read8 := bank
  have cpu0 : e.prog.evalInst (movZ 3 (if a.preset = .mainnet then 0xc258 else 0x2858)) s0 = (put s0 3 (addr (if a.preset = .mainnet then 0xc258 else 0x2858))).advancePC := by
    rw [movZStep];cases a.preset <;> rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=movZ 3 (if a.preset = .mainnet then 0xc258 else 0x2858)) rfl rfl rfl 3 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : Copied m a 0 s1.mem.read8 := by rw [m0]; exact b0
  have cpu1 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) (if a.preset = .mainnet then 41 else 0) 16) s1 = (put s1 3 (addr (descriptor a.preset))).advancePC := by
    change (put s1 3 ((get s1 3 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x0];cases a.preset <;> rfl
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 3 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : Copied m a 0 s2.mem.read8 := by rw [m1]; exact b1
  have cpu2 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) s2 = (put s2 3 (addr (a.pre + descriptor a.preset))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 0) (r 3)) s2 = _
    rw [addRegStep,x1,r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,show ∀ n l, addr n + addr l = addr (n+l) from fun n l => (BitVec.ofNat_add _ _).symm]
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : Copied m a 0 s3.mem.read8 := by rw [m2]; exact b2
  have span3 : Input a (a.pre + descriptor a.preset) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := readAt ha h3 (by decide) 1 3 0 (by decide) rfl
    (inRead ha h3 (span3.fit he) span3.read)
    (by rw [x2];exact BitVec.add_zero _) (a.offset) ((fromPre he span3 b3) |>.trans he.payload)
  have b4 : Copied m a 0 s4.mem.read8 := by rw [m3]; exact b3
  have cpu4 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s4 = (put s4 1 (addr (header a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s4 = _
    rw [addRegStep,x3,r3 0 (by decide) (by decide),r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,show ∀ n l, addr n + addr l = addr (n+l) from fun n l => (BitVec.ofNat_add _ _).symm];rfl
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu4 [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have b5 : Copied m a 0 s5.mem.read8 := by rw [m4]; exact b4
  have cpu5 : e.prog.evalInst (movZ 3 248) s5 = (put s5 3 (addr (248))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := register ha h5 (by decide)
    (op:=movZ 3 248) rfl rfl rfl 3 (by decide) _ cpu5 [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  have b6 : Copied m a 0 s6.mem.read8 := by rw [m5]; exact b5
  obtain ⟨s7,h7,p6,wr6,r6⟩ := publish ha h6 (by decide)
    (he.wordFits (d:=0*8) (by decide)) (output (a:=a) (j:=0) (by decide)) 3 2 0 rfl
    (by rw [r5 2 (by decide) (by decide),r4 2 (by decide) (by decide),r3 2 (by decide) (by decide),r2 2 (by decide) (by decide),r1 2 (by decide) (by decide),r0 2 (by decide) (by decide),g2];exact BitVec.add_zero _) (v:=248) (by decide) x5
  have b7 := record b6 he (by decide) (by decide) wr6 (by rfl)
  exact ⟨_,
    h7,
    ((((((p0.join p1).join p2).join p3).join p4).join p5).join p6),
    b7,
    (by rw [r6 0, r5 0 (by decide) (by decide), r4 0 (by decide) (by decide), r3 0 (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide) (by decide), r0 0 (by decide) (by decide), g0]),
    (by rw [r6 2, r5 2 (by decide) (by decide), r4 2 (by decide) (by decide), r3 2 (by decide) (by decide), r2 2 (by decide) (by decide), r1 2 (by decide) (by decide), r0 2 (by decide) (by decide), g2]),
    (by rw [r6 1, r5 1 (by decide) (by decide), x4])⟩

end Lantern.Proofs.ARM64.UpgradeBid
