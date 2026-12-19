import LanternProofs.StoreResizeChunk
import LanternProofs.ARM64.StoreCopy.Gate
import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.Pointers

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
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



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

variable {site : Site}

theorem runWord (ha : admitted e m a) (he : Entry m a)
    (vld : Valid a (region a site)) (hi : idx+8 ≤ (region a site).len) (al : idx%8 = 0)
    (h : Ready e (baseOf site+12) s)
    (ptr : Pointers s (region a site) idx) :
    ∃ t, Ready e (rear site ((region a site).len-(idx+8))) t ∧
      Segment e s t (wordLog e a site idx) ∧
      Moved s.mem.read8 t.mem.read8 ((region a site).src + idx) ((region a site).dst + idx) 8 ∧
      Keeps s t ∧ Pointers t (region a site) (idx+8) := by
  let q := region a site
  have small : (region a site).len-(idx+8) < 2^64 := by have := (vld.fits he).2.2;omega
  have rs := vld.input he hi al
  have ds := vld.sink he hi al
  obtain ⟨s1,h1,p0,val,r0,m0⟩ := readAt ha h (by cases site <;> decide) 9 1 0 (by decide)
    (by cases site <;> rfl) (inRead ha h rs.fit rs.rd)
    (by rw [ptr.src];exact BitVec.add_zero _) _ rfl
  obtain ⟨s14,h14,p1,wr,r1⟩ := publish ha h1 (by cases site <;> decide) ds.fit ds.wr 9 7 0
    (by cases site <;> rfl) (by rw [r0 7 (by decide) (by decide),ptr.dst];exact BitVec.add_zero _)
    (v:=u64At s.mem.read8 (q.src + idx)) (StoreSize.u64At_lt ..) (by rw [ite_eq_right (by decide)];exact val)
  rw [m0] at wr
  have mv := Moved.word wr
  have path := p0.join p1
  have cpu14 : e.prog.evalInst (immOp .ADD 1 1 8) s14 = (put s14 1 (addr (q.src+(idx+8)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r1 1,r0 1 (by decide) (by decide),ptr.src];exact congrArg (fun z => (put s14 1 z).advancePC) (plusAddr _ 8 _ (Nat.add_assoc ..))
  obtain ⟨s15,h15,p14,x14,r14,m14⟩ := register ha h14 (by cases site <;> decide)
    (op:=immOp .ADD 1 1 8) (by cases site <;> rfl) rfl rfl 1 (by decide) _ cpu14 []
    (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩)
  have cpu15 : e.prog.evalInst (immOp .ADD 7 7 8) s15 = (put s15 7 (addr (q.dst+(idx+8)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r14 7 (by decide) (by decide),r1 7,r0 7 (by decide) (by decide),ptr.dst];exact congrArg (fun z => (put s15 7 z).advancePC) (plusAddr _ 8 _ (Nat.add_assoc ..))
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by cases site <;> decide)
    (op:=immOp .ADD 7 7 8) (by cases site <;> rfl) rfl rfl 7 (by decide) _ cpu15 []
    (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
  have cpu16 : e.prog.evalInst (immOp .SUB 3 3 8) s16 = (put s16 3 (addr (q.len-(idx+8)))).advancePC := by
    change (put s16 3 (AddWithCarry64 (get s16 3) (~~~(addr 8)) true).1).advancePC = _
    rw [subResult,r15 3 (by decide) (by decide),r14 3 (by decide) (by decide),r1 3,r0 3 (by decide) (by decide),ptr.len,decWidth hi]
  obtain ⟨s17,h17,p16,x16,r16,m16⟩ := register ha h16 (by cases site <;> decide)
    (op:=immOp .SUB 3 3 8) (by cases site <;> rfl) rfl rfl 3 (by decide) _ cpu16 []
    (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  obtain ⟨t,hend,p17,m17,r17⟩ := cbnz ha h17 (by cases site <;> decide)
    (j:=baseOf site+12) 3 (-20) (by cases site <;> unfold atPC <;> rw [BitVec.add_assoc] <;> rfl)
    (by cases site <;> rfl) (q.len-(idx+8) ≠ 0)
    (by rw [x16];exact not_congr (addrZero small))
  have finish : Ready e (rear site ((region a site).len-(idx+8))) t := by
    have e1 : baseOf site+17+1 = endOf site := by cases site <;> rfl
    rw [e1,ite_not] at hend
    exact hend
  refine ⟨t,finish,path.join (p14.join (p15.join (p16.join (p17)))),by rw [m17,m16,m15,m14];exact mv,
    ⟨by rw [r17 0,r16 0 (by decide) (by decide),r15 0 (by decide) (by decide),r14 0 (by decide) (by decide),r1 0,r0 0 (by decide) (by decide)],
      by rw [r17 2,r16 2 (by decide) (by decide),r15 2 (by decide) (by decide),r14 2 (by decide) (by decide),r1 2,r0 2 (by decide) (by decide)],
      by rw [r17 5,r16 5 (by decide) (by decide),r15 5 (by decide) (by decide),r14 5 (by decide) (by decide),r1 5,r0 5 (by decide) (by decide)],
      by rw [r17 6,r16 6 (by decide) (by decide),r15 6 (by decide) (by decide),r14 6 (by decide) (by decide),r1 6,r0 6 (by decide) (by decide)],
      by rw [r17 8,r16 8 (by decide) (by decide),r15 8 (by decide) (by decide),r14 8 (by decide) (by decide),r1 8,r0 8 (by decide) (by decide)]⟩,
    ⟨by rw [r17 1,r16 1 (by decide) (by decide),r15 1 (by decide) (by decide),x14],
      by rw [r17 7,r16 7 (by decide) (by decide),x15],
      by rw [r17 3,x16]⟩⟩

end Lantern.Proofs.ARM64.StoreCopy
