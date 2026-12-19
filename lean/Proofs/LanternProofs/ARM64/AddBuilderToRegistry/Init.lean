import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.AddBuilderToRegistry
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

def initLog (e : Env) (a : Args) : List Event := [
    ev e 0 (rd (a.state+48) 8),
    ev e 1,
    ev e 2,
    ev e 3,
    ev e 4,
    ev e 5 (rd (field a) 8),
    ev e 6,
    ev e 7 (rd (field a+8) 8)]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 0 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.version))
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot)) :
    ∃ t, Ready e 8 t ∧
      Segment e s t (initLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.version) ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 7 = addr (field a) ∧
      get t 8 = addr (pos a 0) ∧
      get t 6 = addr (now m a) ∧
      get t 9 = addr (a.count) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : s0.mem.read8 = m := orig
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := readAt ha h0 (by decide) 6 0 48 (by decide) rfl
    (inRead ha h0 (slotSpan he).fit (slotSpan he).rd)
    (by rw [g0];exact (BitVec.ofNat_add (a.state) 48).symm) (u64At m (a.state+48)) (by rw [b0])
  have b1 : s1.mem.read8 = m := by rw [m0];exact b0
  have cpu1 : e.prog.evalInst (.bitfield .W64 .UBFM (r 6) (r 6) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) s1 = (put s1 6 (addr (now m a))).advancePC := by
    rw [shiftSlot,x0,nowShift]
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.bitfield .W64 .UBFM (r 6) (r 6) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 6 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = m := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (movZ 7 (if a.preset = .mainnet then 0xc4f8 else 10616)) s2 = (put s2 7 (addr ((if a.preset = .mainnet then 0xc4f8 else 10616)))).advancePC := by
    rw [movZStep];cases a.preset <;> rfl
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=movZ 7 (if a.preset = .mainnet then 0xc4f8 else 10616)) rfl rfl rfl 7 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : s3.mem.read8 = m := by rw [m2];exact b2
  have cpu3 : e.prog.evalInst (.moveWide .W64 .MOVK (r 7) (if a.preset = .mainnet then 41 else 0) 16) s3 = (put s3 7 (addr (GetIndexForNewBuilder.buildersOffset a.preset))).advancePC := by
    change (put s3 7 ((get s3 7 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x2];cases a.preset <;> rfl
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := register ha h3 (by decide)
    (op:=.moveWide .W64 .MOVK (r 7) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 7 (by decide) _ cpu3 [] (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  have b4 : s4.mem.read8 = m := by rw [m3];exact b3
  have cpu4 : e.prog.evalInst (.addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0) s4 = (put s4 7 (addr (field a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 7) (r 0) (r 7)) s4 = _
    rw [addRegStep,r3 0 (by decide) (by decide),r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x3,show ∀ u v, addr u + addr v = addr (u+v) from fun u v => (BitVec.ofNat_add _ _).symm];rfl
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by decide)
    (op:=.addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu4 [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have b5 : s5.mem.read8 = m := by rw [m4];exact b4
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := readAt ha h5 (by decide) 8 7 0 (by decide) rfl
    (inRead ha h5 (fieldSpan he).fit (fieldSpan he).rd)
    (by rw [x4];exact BitVec.add_zero _) (a.offset) (by rw [b5];exact he.start)
  have b6 : s6.mem.read8 = m := by rw [m5];exact b5
  have cpu6 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 0) (r 8) .LSL 0) s6 = (put s6 8 (addr (pos a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 0) (r 8)) s6 = _
    rw [addRegStep,r5 0 (by decide) (by decide),r4 0 (by decide) (by decide),r3 0 (by decide) (by decide),r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x5,show ∀ u v, addr u + addr v = addr (u+v) from fun u v => (BitVec.ofNat_add _ _).symm];rfl
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := register ha h6 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 0) (r 8) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu6 [] (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  have b7 : s7.mem.read8 = m := by rw [m6];exact b6
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := readAt ha h7 (by decide) 9 7 8 (by decide) rfl
    (inRead ha h7 (countSpan he).fit (countSpan he).rd)
    (by rw [r6 7 (by decide) (by decide),r5 7 (by decide) (by decide),x4];exact (BitVec.ofNat_add (field a) 8).symm) (a.count) (by rw [b7];exact he.length)
  have b8 : s8.mem.read8 = m := by rw [m7];exact b7
  exact ⟨_,
    h8,
    (((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7),
    b8,
    (by rw [r7 0 (by decide) (by decide), r6 0 (by decide) (by decide), r5 0 (by decide) (by decide), r4 0 (by decide) (by decide), r3 0 (by decide) (by decide), r2 0 (by decide) (by decide), r1 0 (by decide) (by decide), r0 0 (by decide) (by decide), g0]),
    (by rw [r7 1 (by decide) (by decide), r6 1 (by decide) (by decide), r5 1 (by decide) (by decide), r4 1 (by decide) (by decide), r3 1 (by decide) (by decide), r2 1 (by decide) (by decide), r1 1 (by decide) (by decide), r0 1 (by decide) (by decide), g1]),
    (by rw [r7 2 (by decide) (by decide), r6 2 (by decide) (by decide), r5 2 (by decide) (by decide), r4 2 (by decide) (by decide), r3 2 (by decide) (by decide), r2 2 (by decide) (by decide), r1 2 (by decide) (by decide), r0 2 (by decide) (by decide), g2]),
    (by rw [r7 3 (by decide) (by decide), r6 3 (by decide) (by decide), r5 3 (by decide) (by decide), r4 3 (by decide) (by decide), r3 3 (by decide) (by decide), r2 3 (by decide) (by decide), r1 3 (by decide) (by decide), r0 3 (by decide) (by decide), g3]),
    (by rw [r7 4 (by decide) (by decide), r6 4 (by decide) (by decide), r5 4 (by decide) (by decide), r4 4 (by decide) (by decide), r3 4 (by decide) (by decide), r2 4 (by decide) (by decide), r1 4 (by decide) (by decide), r0 4 (by decide) (by decide), g4]),
    (by rw [r7 5 (by decide) (by decide), r6 5 (by decide) (by decide), r5 5 (by decide) (by decide), r4 5 (by decide) (by decide), r3 5 (by decide) (by decide), r2 5 (by decide) (by decide), r1 5 (by decide) (by decide), r0 5 (by decide) (by decide), g5]),
    (by rw [r7 7 (by decide) (by decide), r6 7 (by decide) (by decide), r5 7 (by decide) (by decide), x4]),
    (by rw [r7 8 (by decide) (by decide), x6]),
    (by rw [r7 6 (by decide) (by decide), r6 6 (by decide) (by decide), r5 6 (by decide) (by decide), r4 6 (by decide) (by decide), r3 6 (by decide) (by decide), r2 6 (by decide) (by decide), x1]),
    x7⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
