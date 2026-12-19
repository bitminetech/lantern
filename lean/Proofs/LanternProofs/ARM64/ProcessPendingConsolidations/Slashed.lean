import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.ProcessPendingConsolidations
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

variable {xs : Array UInt64}
variable {j : Nat}
def slashedLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 13 (rd (ticket a idx) 8),
    ev e 14,
    ev e 15 (rd (field a) 8),
    ev e 16,
    ev e 17,
    ev e 18 (rd (record a (src a idx)+88) 1),
    ev e 19]


theorem runSlashed (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 xs)
    (hi : idx < a.count)
    (h : Ready e 13 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a)) :
    ∃ t, Ready e (if slashed a idx = true then 45 else 20) t ∧
      Segment e s t (slashedLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (src a idx) ∧
      get t 8 = addr (record a (src a idx)) := by
  let s13 := s
  have h13 : Ready e 13 s13 := h
  have b13 : s13.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s14,h14,p13,x13,r13,m13⟩ := readAt ha h13 (by decide) 7 1 0 (by decide) rfl
    (inRead ha h13 (ticketSpan he hi (off:=0) (by decide)).fit (ticketSpan he hi (off:=0) (by decide)).rd)
    (by rw [g1];exact BitVec.add_zero _) (src a idx) (by rw [b13];exact (read.read (ticketSpan he hi (off:=0) (by decide)).toInput).trans (he.queue idx hi).1)
  have b14 : s14.mem.read8 = s.mem.read8 := by rw [m13]
  have cpu14 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 7) 57 56) s14 = (put s14 8 (addr (128*(src a idx)))).advancePC := by
    change (put s14 8 (get s14 7 <<< (7:Nat))).advancePC = _
    rw [x13,leftShift,Nat.mul_comm]
  obtain ⟨s15,h15,p14,x14,r14,m14⟩ := register ha h14 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 7) 57 56) rfl rfl rfl 8 (by decide) _ cpu14 [] (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩)
  have b15 : s15.mem.read8 = s.mem.read8 := by rw [m14];exact b14
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := readAt ha h15 (by decide) 6 10 0 (by decide) rfl
    (inRead ha h15 (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd)
    (by rw [r14 10 (by decide) (by decide),r13 10 (by decide) (by decide),g10];exact BitVec.add_zero _) (a.offset) (by rw [b15];exact (read.read (fieldSpan he (off:=0) (by decide)).toInput).trans (readOffset he))
  have b16 : s16.mem.read8 = s.mem.read8 := by rw [m15];exact b15
  have cpu16 : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0) s16 = (put s16 6 (addr (a.state+a.offset))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 6) (r 0) (r 6)) s16 = _
    rw [addRegStep,r15 0 (by decide) (by decide),r14 0 (by decide) (by decide),r13 0 (by decide) (by decide),g0,x15]
    exact congrArg (fun w => (put s16 6 w).advancePC) ((BitVec.ofNat_add (a.state) (a.offset)).symm)
  obtain ⟨s17,h17,p16,x16,r16,m16⟩ := register ha h16 (by decide)
    (op:=.addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu16 [] (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have b17 : s17.mem.read8 = s.mem.read8 := by rw [m16];exact b16
  have cpu17 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 6) (r 8) .LSL 0) s17 = (put s17 8 (addr (record a (src a idx)))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 6) (r 8)) s17 = _
    rw [addRegStep,x16,r16 8 (by decide) (by decide),r15 8 (by decide) (by decide),x14]
    exact congrArg (fun w => (put s17 8 w).advancePC) ((BitVec.ofNat_add (a.state+a.offset) (128*(src a idx))).symm)
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h17 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 6) (r 8) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu17 [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  have b18 : s18.mem.read8 = s.mem.read8 := by rw [m17];exact b17
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := readOne ha h18 (by decide) 6 8 88 (by decide) rfl
    (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd
    (by rw [x17];exact (BitVec.ofNat_add (record a (src a idx)) 88).symm) (u8At m (record a (src a idx)+88)) (by rw [b18];exact (read.read (itemSpan he hi (off:=88) (n:=1) (by decide))).trans (byteEq _ _))
  have b19 : s19.mem.read8 = s.mem.read8 := by rw [m18];exact b18
  obtain ⟨s20,h20,p19,m19,r19⟩ := cbnz ha h19 (by decide) (j:=45) 6 104
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (slashed a idx = true)
    (by rw [x18];exact rowNonzero he hi)
  have b20 : s20.mem.read8 = s.mem.read8 := by rw [m19];exact b19
  exact ⟨_,
    h20,
    ((((((p13.join p14).join p15).join p16).join p17).join p18).join p19),
    b20,
    (by rw [r19 0, r18 0 (by decide) (by decide), r17 0 (by decide) (by decide), r16 0 (by decide) (by decide), r15 0 (by decide) (by decide), r14 0 (by decide) (by decide), r13 0 (by decide) (by decide), g0]),
    (by rw [r19 1, r18 1 (by decide) (by decide), r17 1 (by decide) (by decide), r16 1 (by decide) (by decide), r15 1 (by decide) (by decide), r14 1 (by decide) (by decide), r13 1 (by decide) (by decide), g1]),
    (by rw [r19 2, r18 2 (by decide) (by decide), r17 2 (by decide) (by decide), r16 2 (by decide) (by decide), r15 2 (by decide) (by decide), r14 2 (by decide) (by decide), r13 2 (by decide) (by decide), g2]),
    (by rw [r19 3, r18 3 (by decide) (by decide), r17 3 (by decide) (by decide), r16 3 (by decide) (by decide), r15 3 (by decide) (by decide), r14 3 (by decide) (by decide), r13 3 (by decide) (by decide), g3]),
    (by rw [r19 4, r18 4 (by decide) (by decide), r17 4 (by decide) (by decide), r16 4 (by decide) (by decide), r15 4 (by decide) (by decide), r14 4 (by decide) (by decide), r13 4 (by decide) (by decide), g4]),
    (by rw [r19 11, r18 11 (by decide) (by decide), r17 11 (by decide) (by decide), r16 11 (by decide) (by decide), r15 11 (by decide) (by decide), r14 11 (by decide) (by decide), r13 11 (by decide) (by decide), g11]),
    (by rw [r19 10, r18 10 (by decide) (by decide), r17 10 (by decide) (by decide), r16 10 (by decide) (by decide), r15 10 (by decide) (by decide), r14 10 (by decide) (by decide), r13 10 (by decide) (by decide), g10]),
    (by rw [r19 7, r18 7 (by decide) (by decide), r17 7 (by decide) (by decide), r16 7 (by decide) (by decide), r15 7 (by decide) (by decide), r14 7 (by decide) (by decide), x13]),
    (by rw [r19 8, r18 8 (by decide) (by decide), x17])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
