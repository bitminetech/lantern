import LanternProofs.StoreResizeArithmetic
import LanternProofs.ARM64.StoreCopy.CpuLemmas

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
def capacityLog (e : Env) (_a : Args) : List Event := [
    ev e 17,
    ev e 18,
    ev e 19,
    ev e 20]


theorem runCapacity (ha : admitted e m a) (he : Entry m a)
    (fits : offsetOf a ≤ a.capacity)
    (h : Ready e 17 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (offsetOf a))
    (g8 : get s 8 = addr (nodeStride a.preset))
    (g3 : get s 3 = addr (a.capacity)) :
    ∃ t, Ready e (if slots a < a.validators then 103 else 21) t ∧
      Segment e s t (capacityLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.store) ∧
      get t 2 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (offsetOf a) ∧
      get t 8 = addr (nodeStride a.preset) := by
  let s17 := s
  have h17 : Ready e 17 s17 := h
  have b17 : s17.mem.read8 = s.mem.read8 := rfl
  have cpu17 : e.prog.evalInst (.addSubShift .W64 .SUB (r 3) (r 3) (r 6) .LSL 0) s17 = (put s17 3 (addr (a.capacity-offsetOf a))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 3) (r 3) (r 6)) s17 = _
    rw [subRegStep,g3,g6,addrDiff fits]
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h17 (by decide)
    (op:=.addSubShift .W64 .SUB (r 3) (r 3) (r 6) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu17 [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  have b18 : s18.mem.read8 = s.mem.read8 := by rw [m17]
  have cpu18 : e.prog.evalInst (.bitfield .W64 .UBFM (r 3) (r 3) 5 63) s18 = (put s18 3 (addr (slots a))).advancePC := by
    have mv : e.prog.evalInst (.bitfield .W64 .UBFM (r 3) (r 3) 5 63) s18 = (put s18 3 (get s18 3 >>> (5:Nat))).advancePC := by
      generalize a.preset = pr
      cases pr <;> rfl
    rw [mv,x17];exact congrArg (fun w => (put s18 3 w).advancePC) (slotShift he)
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := register ha h18 (by decide)
    (op:=.bitfield .W64 .UBFM (r 3) (r 3) 5 63) rfl rfl rfl 3 (by decide) _ cpu18 [] (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩)
  have b19 : s19.mem.read8 = s.mem.read8 := by rw [m18];exact b18
  obtain ⟨s20,h20,p19,flags19,m19,r19⟩ := compareStep ha h19 (by decide) 3 5 rfl
  have b20 : s20.mem.read8 = s.mem.read8 := by rw [m19];exact b19
  obtain ⟨s21,h21,p20,m20,r20⟩ := branch ha h20 (by decide) (j:=103) .CC 332
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (slots a < a.validators)
    (by rw [flags19,subZero,x18,r18 5 (by decide) (by decide),r17 5 (by decide) (by decide),g5,addrVal (by have := bounds he;unfold slots;omega : slots a < 2^64),addrVal (by have := bounds he;omega : a.validators < 2^64)])
  have b21 : s21.mem.read8 = s.mem.read8 := by rw [m20];exact b20
  exact ⟨_,
    h21,
    (((p17.join p18).join p19).join p20),
    b21,
    (by rw [r20 0, r19 0, r18 0 (by decide) (by decide), r17 0 (by decide) (by decide), g0]),
    (by rw [r20 2, r19 2, r18 2 (by decide) (by decide), r17 2 (by decide) (by decide), g2]),
    (by rw [r20 5, r19 5, r18 5 (by decide) (by decide), r17 5 (by decide) (by decide), g5]),
    (by rw [r20 6, r19 6, r18 6 (by decide) (by decide), r17 6 (by decide) (by decide), g6]),
    (by rw [r20 8, r19 8, r18 8 (by decide) (by decide), r17 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.StoreCopy
