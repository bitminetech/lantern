import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def epochLog (e : Env) (a : Args) : List Event := [
    ev e 13 (rd (a.bitPtr) 8),
    ev e 14 (rd (a.epochPtr) 8),
    ev e 15,
    ev e 16,
    ev e 17,
    ev e 18 (rd (a.state+48) 8),
    ev e 19,
    ev e 20,
    ev e 21]


theorem runEpoch (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8)
    (h : Ready e 13 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.bitPtr))
    (g2 : get s 2 = addr (a.epochPtr))
    (_g3 : get s 3 = addr (a.scratch))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g9 : get s 9 = addr (field a)) :
    ∃ t, Ready e (if a.epoch = current a then 28 else 22) t ∧
      Segment e s t (epochLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (flagsField a) ∧
      get t 8 = addr (current a) := by
  let s13 := s
  have h13 : Ready e 13 s13 := h
  have b13 : s13.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s14,h14,p13,x13,r13,m13⟩ := readAt ha h13 (by decide) 3 1 0 (by decide) rfl
    (inRead ha h13 (bitSpan he).fit (bitSpan he).rd)
    (by rw [g1];exact BitVec.add_zero _) (a.bit) (by rw [b13];exact (read.read he (bitSpan he).toInput).trans he.flag)
  have b14 : s14.mem.read8 = s.mem.read8 := by rw [m13]
  obtain ⟨s15,h15,p14,x14,r14,m14⟩ := readAt ha h14 (by decide) 2 2 0 (by decide) rfl
    (inRead ha h14 (epochSpan he).fit (epochSpan he).rd)
    (by rw [r13 2 (by decide) (by decide),g2];exact BitVec.add_zero _) (a.epoch) (by rw [b14];exact (read.read he (epochSpan he).toInput).trans he.request)
  have b15 : s15.mem.read8 = s.mem.read8 := by rw [m14];exact b14
  have cpu15 : e.prog.evalInst (movZ 10 (if a.preset = .mainnet then 328 else 6984)) s15 = (put s15 10 (addr (if a.preset = .mainnet then 0x148 else 0x1b48))).advancePC := by
    rw [movZStep];cases a.preset <;> rfl
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by decide)
    (op:=movZ 10 (if a.preset = .mainnet then 328 else 6984)) rfl rfl rfl 10 (by decide) _ cpu15 [] (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
  have b16 : s16.mem.read8 = s.mem.read8 := by rw [m15];exact b15
  have cpu16 : e.prog.evalInst (.moveWide .W64 .MOVK (r 10) (if a.preset = .mainnet then 41 else 0) 16) s16 = (put s16 10 (addr (flagsOffset a.preset))).advancePC := by
    change (put s16 10 ((get s16 10 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x15];cases a.preset <;> rfl
  obtain ⟨s17,h17,p16,x16,r16,m16⟩ := register ha h16 (by decide)
    (op:=.moveWide .W64 .MOVK (r 10) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 10 (by decide) _ cpu16 [] (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have b17 : s17.mem.read8 = s.mem.read8 := by rw [m16];exact b16
  have cpu17 : e.prog.evalInst (.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) s17 = (put s17 10 (addr (flagsField a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 10) (r 0) (r 10)) s17 = _
    rw [addRegStep,r16 0 (by decide) (by decide),r15 0 (by decide) (by decide),r14 0 (by decide) (by decide),r13 0 (by decide) (by decide),g0,x16]
    exact congrArg (fun w => (put s17 10 w).advancePC) ((BitVec.ofNat_add (a.state) (flagsOffset a.preset)).symm)
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h17 (by decide)
    (op:=.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) rfl rfl rfl 10 (by decide) _ cpu17 [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  have b18 : s18.mem.read8 = s.mem.read8 := by rw [m17];exact b17
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := readAt ha h18 (by decide) 8 0 48 (by decide) rfl
    (inRead ha h18 (slotSpan he).fit (slotSpan he).rd)
    (by rw [r17 0 (by decide) (by decide),r16 0 (by decide) (by decide),r15 0 (by decide) (by decide),r14 0 (by decide) (by decide),r13 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add (a.state) 48).symm) (a.slot) (by rw [b18];exact (read.read he (slotSpan he).toInput).trans he.clock)
  have b19 : s19.mem.read8 = s.mem.read8 := by rw [m18];exact b18
  have cpu19 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 8) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) s19 = (put s19 8 (addr (current a))).advancePC := by
    rw [shiftSlot,x18,clockShift he]
  obtain ⟨s20,h20,p19,x19,r19,m19⟩ := register ha h19 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 8) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 8 (by decide) _ cpu19 [] (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  have b20 : s20.mem.read8 = s.mem.read8 := by rw [m19];exact b19
  obtain ⟨s21,h21,p20,flags20,m20,r20⟩ := compareStep ha h20 (by decide) 2 8 rfl
  have b21 : s21.mem.read8 = s.mem.read8 := by rw [m20];exact b20
  obtain ⟨s22,h22,p21,m21,r21⟩ := branch ha h21 (by decide) (j:=28) .EQ 28
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.epoch = current a)
    (by rw [flags20,r19 2 (by decide) (by decide),r18 2 (by decide) (by decide),r17 2 (by decide) (by decide),r16 2 (by decide) (by decide),r15 2 (by decide) (by decide),x14,x19];simp only [ConditionHolds,subZ];exact wordEq he.epochLt (currentLt he))
  have b22 : s22.mem.read8 = s.mem.read8 := by rw [m21];exact b21
  exact ⟨_,
    h22,
    ((((((((p13.join p14).join p15).join p16).join p17).join p18).join p19).join p20).join p21),
    b22,
    (by rw [r21 0, r20 0, r19 0 (by decide) (by decide), r18 0 (by decide) (by decide), r17 0 (by decide) (by decide), r16 0 (by decide) (by decide), r15 0 (by decide) (by decide), r14 0 (by decide) (by decide), r13 0 (by decide) (by decide), g0]),
    (by rw [r21 2, r20 2, r19 2 (by decide) (by decide), r18 2 (by decide) (by decide), r17 2 (by decide) (by decide), r16 2 (by decide) (by decide), r15 2 (by decide) (by decide), x14]),
    (by rw [r21 3, r20 3, r19 3 (by decide) (by decide), r18 3 (by decide) (by decide), r17 3 (by decide) (by decide), r16 3 (by decide) (by decide), r15 3 (by decide) (by decide), r14 3 (by decide) (by decide), x13]),
    (by rw [r21 4, r20 4, r19 4 (by decide) (by decide), r18 4 (by decide) (by decide), r17 4 (by decide) (by decide), r16 4 (by decide) (by decide), r15 4 (by decide) (by decide), r14 4 (by decide) (by decide), r13 4 (by decide) (by decide), g4]),
    (by rw [r21 5, r20 5, r19 5 (by decide) (by decide), r18 5 (by decide) (by decide), r17 5 (by decide) (by decide), r16 5 (by decide) (by decide), r15 5 (by decide) (by decide), r14 5 (by decide) (by decide), r13 5 (by decide) (by decide), g5]),
    (by rw [r21 9, r20 9, r19 9 (by decide) (by decide), r18 9 (by decide) (by decide), r17 9 (by decide) (by decide), r16 9 (by decide) (by decide), r15 9 (by decide) (by decide), r14 9 (by decide) (by decide), r13 9 (by decide) (by decide), g9]),
    (by rw [r21 10, r20 10, r19 10 (by decide) (by decide), r18 10 (by decide) (by decide), x17]),
    (by rw [r21 8, r20 8, x19])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
