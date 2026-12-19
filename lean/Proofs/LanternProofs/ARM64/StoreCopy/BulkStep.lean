import LanternProofs.StoreResizeChunk
import LanternProofs.ARM64.StoreCopy.Gate
import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.Pairs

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

theorem runBulk (ha : admitted e m a) (he : Entry m a)
    (vld : Valid a (region a site)) (hi : idx+64 ≤ (region a site).len) (_al : idx%8 = 0)
    (h : Ready e (baseOf site+2) s)
    (ptr : Pointers s (region a site) idx) :
    ∃ t, Ready e (front site ((region a site).len-(idx+64))) t ∧
      Segment e s t (bulkLog e a site idx) ∧
      Moved s.mem.read8 t.mem.read8 ((region a site).src + idx) ((region a site).dst + idx) 64 ∧
      Keeps s t ∧ Pointers t (region a site) (idx+64) := by
  let q := region a site
  have small : (region a site).len-(idx+64) < 2^64 := by have := (vld.fits he).2.2;omega
  obtain ⟨s6,h6,path,mv,r0⟩ := transfer ha he vld hi h ptr
  have cpu6 : e.prog.evalInst (immOp .ADD 1 1 64) s6 = (put s6 1 (addr (q.src+(idx+64)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r0 1,ptr.src];exact congrArg (fun z => (put s6 1 z).advancePC) (plusAddr _ 64 _ (Nat.add_assoc ..))
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := register ha h6 (by cases site <;> decide)
    (op:=immOp .ADD 1 1 64) (by cases site <;> rfl) rfl rfl 1 (by decide) _ cpu6 []
    (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  have cpu7 : e.prog.evalInst (immOp .ADD 7 7 64) s7 = (put s7 7 (addr (q.dst+(idx+64)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r6 7 (by decide) (by decide),r0 7,ptr.dst];exact congrArg (fun z => (put s7 7 z).advancePC) (plusAddr _ 64 _ (Nat.add_assoc ..))
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := register ha h7 (by cases site <;> decide)
    (op:=immOp .ADD 7 7 64) (by cases site <;> rfl) rfl rfl 7 (by decide) _ cpu7 []
    (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  have cpu8 : e.prog.evalInst (immOp .SUB 3 3 64) s8 = (put s8 3 (addr (q.len-(idx+64)))).advancePC := by
    change (put s8 3 (AddWithCarry64 (get s8 3) (~~~(addr 64)) true).1).advancePC = _
    rw [subResult,r7 3 (by decide) (by decide),r6 3 (by decide) (by decide),r0 3,ptr.len,decWidth hi]
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := register ha h8 (by cases site <;> decide)
    (op:=immOp .SUB 3 3 64) (by cases site <;> rfl) rfl rfl 3 (by decide) _ cpu8 []
    (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  obtain ⟨s10,h10,p9,flags,m9,r9⟩ := compareImm ha h9 (by cases site <;> decide)
    3 64 (by cases site <;> rfl)
  obtain ⟨t,hend,p10,m10,r10⟩ := branch ha h10 (by cases site <;> decide)
    (j:=baseOf site+2) .CS (-32) (by cases site <;> unfold atPC <;> rw [BitVec.add_assoc] <;> rfl)
    (by cases site <;> rfl) (64 ≤ q.len-(idx+64))
    (by rw [flags];simp only [ConditionHolds,subC,decide_eq_true_eq];rw [x8,addrVal small];rfl)
  have finish : Ready e (front site ((region a site).len-(idx+64))) t := by
    unfold front
    simp only [← Nat.not_lt,ite_not] at hend
    exact hend
  refine ⟨t,finish,path.join (p6.join (p7.join (p8.join (p9.join (p10))))),by rw [m10,m9,m8,m7,m6];exact mv,
    ⟨by rw [r10 0,r9 0,r8 0 (by decide) (by decide),r7 0 (by decide) (by decide),r6 0 (by decide) (by decide),r0 0],
      by rw [r10 2,r9 2,r8 2 (by decide) (by decide),r7 2 (by decide) (by decide),r6 2 (by decide) (by decide),r0 2],
      by rw [r10 5,r9 5,r8 5 (by decide) (by decide),r7 5 (by decide) (by decide),r6 5 (by decide) (by decide),r0 5],
      by rw [r10 6,r9 6,r8 6 (by decide) (by decide),r7 6 (by decide) (by decide),r6 6 (by decide) (by decide),r0 6],
      by rw [r10 8,r9 8,r8 8 (by decide) (by decide),r7 8 (by decide) (by decide),r6 8 (by decide) (by decide),r0 8]⟩,
    ⟨by rw [r10 1,r9 1,r8 1 (by decide) (by decide),r7 1 (by decide) (by decide),x6],
      by rw [r10 7,r9 7,r8 7 (by decide) (by decide),x7],
      by rw [r10 3,r9 3,x8]⟩⟩

end Lantern.Proofs.ARM64.StoreCopy
