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
def amountLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 26 (rd (record a (src a idx)+80) 8),
    ev e 27 (rd (field a+16) 8),
    ev e 28,
    ev e 29,
    ev e 30,
    ev e 31,
    ev e 32,
    ev e 33 (rd (cell a (src a idx)) 8),
    ev e 34,
    ev e 35]


theorem runAmount (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 xs)
    (hi : idx < a.count)
    (h : Ready e 26 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (ticket a idx))
    (g2 : get s 2 = addr (a.count - idx))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (following a))
    (g11 : get s 11 = addr (queueField a))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (src a idx))
    (g8 : get s 8 = addr (record a (src a idx)))
    (g5 : get s 5 = addr (dst a idx)) :
    ∃ t, Ready e (if effective a idx ≤ bal xs (src a idx) then 37 else 36) t ∧
      Segment e s t (amountLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (ticket a idx) ∧
      get t 2 = addr (a.count - idx) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (following a) ∧
      get t 11 = addr (queueField a) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (cell a (src a idx)) ∧
      get t 5 = addr (cell a (dst a idx)) ∧
      get t 6 = addr (bal xs (src a idx)) ∧
      get t 8 = addr (effective a idx) := by
  let s26 := s
  have h26 : Ready e 26 s26 := h
  have b26 : s26.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s27,h27,p26,x26,r26,m26⟩ := readAt ha h26 (by decide) 8 8 80 (by decide) rfl
    (inRead ha h26 (itemAligned he hi (off:=80) (by decide) (by decide)).fit (itemAligned he hi (off:=80) (by decide) (by decide)).rd)
    (by rw [g8];exact (BitVec.ofNat_add (record a (src a idx)) 80).symm) (effective a idx) (by rw [b26];exact (read.read (itemAligned he hi (off:=80) (by decide) (by decide)).toInput).trans (rows he hi).1)
  have b27 : s27.mem.read8 = s.mem.read8 := by rw [m26]
  obtain ⟨s28,h28,p27,x27,r27,m27⟩ := readAt ha h27 (by decide) 6 10 16 (by decide) rfl
    (inRead ha h27 (fieldSpan he (off:=16) (by decide)).fit (fieldSpan he (off:=16) (by decide)).rd)
    (by rw [r26 10 (by decide) (by decide),g10];exact (BitVec.ofNat_add (field a) 16).symm) (a.start) (by rw [b27];exact (read.read (fieldSpan he (off:=16) (by decide)).toInput).trans he.balanceOffset)
  have b28 : s28.mem.read8 = s.mem.read8 := by rw [m27];exact b27
  have cpu28 : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0) s28 = (put s28 6 (addr (a.state+a.start))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 6) (r 0) (r 6)) s28 = _
    rw [addRegStep,r27 0 (by decide) (by decide),r26 0 (by decide) (by decide),g0,x27]
    exact congrArg (fun w => (put s28 6 w).advancePC) ((BitVec.ofNat_add (a.state) (a.start)).symm)
  obtain ⟨s29,h29,p28,x28,r28,m28⟩ := register ha h28 (by decide)
    (op:=.addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu28 [] (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have b29 : s29.mem.read8 = s.mem.read8 := by rw [m28];exact b28
  have cpu29 : e.prog.evalInst (.bitfield .W64 .UBFM (r 7) (r 7) 61 60) s29 = (put s29 7 (addr (8*(src a idx)))).advancePC := by
    change (put s29 7 (get s29 7 <<< (3:Nat))).advancePC = _
    rw [r28 7 (by decide) (by decide),r27 7 (by decide) (by decide),r26 7 (by decide) (by decide),g7,leftShift,Nat.mul_comm]
  obtain ⟨s30,h30,p29,x29,r29,m29⟩ := register ha h29 (by decide)
    (op:=.bitfield .W64 .UBFM (r 7) (r 7) 61 60) rfl rfl rfl 7 (by decide) _ cpu29 [] (Event.mk.injEq .. |>.mpr ⟨h29.pc,h29.sp,rfl,rfl⟩)
  have b30 : s30.mem.read8 = s.mem.read8 := by rw [m29];exact b29
  have cpu30 : e.prog.evalInst (.addSubShift .W64 .ADD (r 7) (r 6) (r 7) .LSL 0) s30 = (put s30 7 (addr (cell a (src a idx)))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 7) (r 6) (r 7)) s30 = _
    rw [addRegStep,r29 6 (by decide) (by decide),x28,x29]
    exact congrArg (fun w => (put s30 7 w).advancePC) ((BitVec.ofNat_add (a.state+a.start) (8*(src a idx))).symm)
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := register ha h30 (by decide)
    (op:=.addSubShift .W64 .ADD (r 7) (r 6) (r 7) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu30 [] (Event.mk.injEq .. |>.mpr ⟨h30.pc,h30.sp,rfl,rfl⟩)
  have b31 : s31.mem.read8 = s.mem.read8 := by rw [m30];exact b30
  have cpu31 : e.prog.evalInst (.bitfield .W64 .UBFM (r 5) (r 5) 61 60) s31 = (put s31 5 (addr (8*(dst a idx)))).advancePC := by
    change (put s31 5 (get s31 5 <<< (3:Nat))).advancePC = _
    rw [r30 5 (by decide) (by decide),r29 5 (by decide) (by decide),r28 5 (by decide) (by decide),r27 5 (by decide) (by decide),r26 5 (by decide) (by decide),g5,leftShift,Nat.mul_comm]
  obtain ⟨s32,h32,p31,x31,r31,m31⟩ := register ha h31 (by decide)
    (op:=.bitfield .W64 .UBFM (r 5) (r 5) 61 60) rfl rfl rfl 5 (by decide) _ cpu31 [] (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩)
  have b32 : s32.mem.read8 = s.mem.read8 := by rw [m31];exact b31
  have cpu32 : e.prog.evalInst (.addSubShift .W64 .ADD (r 5) (r 6) (r 5) .LSL 0) s32 = (put s32 5 (addr (cell a (dst a idx)))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 5) (r 6) (r 5)) s32 = _
    rw [addRegStep,r31 6 (by decide) (by decide),r30 6 (by decide) (by decide),r29 6 (by decide) (by decide),x28,x31]
    exact congrArg (fun w => (put s32 5 w).advancePC) ((BitVec.ofNat_add (a.state+a.start) (8*(dst a idx))).symm)
  obtain ⟨s33,h33,p32,x32,r32,m32⟩ := register ha h32 (by decide)
    (op:=.addSubShift .W64 .ADD (r 5) (r 6) (r 5) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu32 [] (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have b33 : s33.mem.read8 = s.mem.read8 := by rw [m32];exact b32
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := readAt ha h33 (by decide) 6 7 0 (by decide) rfl
    (inRead ha h33 (cellSpan he (he.indices idx hi).1).fit (cellSpan he (he.indices idx hi).1).rd)
    (by rw [r32 7 (by decide) (by decide),r31 7 (by decide) (by decide),x30];exact BitVec.add_zero _) (bal xs (src a idx)) (by rw [b33];exact read.stored.2 _ (he.indices idx hi).1)
  have b34 : s34.mem.read8 = s.mem.read8 := by rw [m33];exact b33
  obtain ⟨s35,h35,p34,flags34,m34,r34⟩ := compareStep ha h34 (by decide) 6 8 rfl
  have b35 : s35.mem.read8 = s.mem.read8 := by rw [m34];exact b34
  obtain ⟨s36,h36,p35,m35,r35⟩ := branch ha h35 (by decide) (j:=37) .CS 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (effective a idx ≤ bal xs (src a idx))
    (by rw [flags34];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x33,r33 8 (by decide) (by decide),r32 8 (by decide) (by decide),r31 8 (by decide) (by decide),r30 8 (by decide) (by decide),r29 8 (by decide) (by decide),r28 8 (by decide) (by decide),r27 8 (by decide) (by decide),x26,addrVal (balLt ..),addrVal (effLt ..)])
  have b36 : s36.mem.read8 = s.mem.read8 := by rw [m35];exact b35
  exact ⟨_,
    h36,
    (((((((((p26.join p27).join p28).join p29).join p30).join p31).join p32).join p33).join p34).join p35),
    b36,
    (by rw [r35 0, r34 0, r33 0 (by decide) (by decide), r32 0 (by decide) (by decide), r31 0 (by decide) (by decide), r30 0 (by decide) (by decide), r29 0 (by decide) (by decide), r28 0 (by decide) (by decide), r27 0 (by decide) (by decide), r26 0 (by decide) (by decide), g0]),
    (by rw [r35 1, r34 1, r33 1 (by decide) (by decide), r32 1 (by decide) (by decide), r31 1 (by decide) (by decide), r30 1 (by decide) (by decide), r29 1 (by decide) (by decide), r28 1 (by decide) (by decide), r27 1 (by decide) (by decide), r26 1 (by decide) (by decide), g1]),
    (by rw [r35 2, r34 2, r33 2 (by decide) (by decide), r32 2 (by decide) (by decide), r31 2 (by decide) (by decide), r30 2 (by decide) (by decide), r29 2 (by decide) (by decide), r28 2 (by decide) (by decide), r27 2 (by decide) (by decide), r26 2 (by decide) (by decide), g2]),
    (by rw [r35 3, r34 3, r33 3 (by decide) (by decide), r32 3 (by decide) (by decide), r31 3 (by decide) (by decide), r30 3 (by decide) (by decide), r29 3 (by decide) (by decide), r28 3 (by decide) (by decide), r27 3 (by decide) (by decide), r26 3 (by decide) (by decide), g3]),
    (by rw [r35 4, r34 4, r33 4 (by decide) (by decide), r32 4 (by decide) (by decide), r31 4 (by decide) (by decide), r30 4 (by decide) (by decide), r29 4 (by decide) (by decide), r28 4 (by decide) (by decide), r27 4 (by decide) (by decide), r26 4 (by decide) (by decide), g4]),
    (by rw [r35 11, r34 11, r33 11 (by decide) (by decide), r32 11 (by decide) (by decide), r31 11 (by decide) (by decide), r30 11 (by decide) (by decide), r29 11 (by decide) (by decide), r28 11 (by decide) (by decide), r27 11 (by decide) (by decide), r26 11 (by decide) (by decide), g11]),
    (by rw [r35 10, r34 10, r33 10 (by decide) (by decide), r32 10 (by decide) (by decide), r31 10 (by decide) (by decide), r30 10 (by decide) (by decide), r29 10 (by decide) (by decide), r28 10 (by decide) (by decide), r27 10 (by decide) (by decide), r26 10 (by decide) (by decide), g10]),
    (by rw [r35 7, r34 7, r33 7 (by decide) (by decide), r32 7 (by decide) (by decide), r31 7 (by decide) (by decide), x30]),
    (by rw [r35 5, r34 5, r33 5 (by decide) (by decide), x32]),
    (by rw [r35 6, r34 6, x33]),
    (by rw [r35 8, r34 8, r33 8 (by decide) (by decide), r32 8 (by decide) (by decide), r31 8 (by decide) (by decide), r30 8 (by decide) (by decide), r29 8 (by decide) (by decide), r28 8 (by decide) (by decide), r27 8 (by decide) (by decide), x26])⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
