import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)
def finalLog (e : Env) (a : Args) : List Event := [
    ev e 15,
    ev e 16,
    ev e 17,
    ev e 18 (rd (flagsField a+120) 8),
    ev e 19,
    ev e 20,
    ev e 21]


theorem runFinal (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 0)
    (h : Ready e 15 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.config))
    (g3 : get s 3 = addr (a.out))
    (g7 : get s 7 = addr (a.validators))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (current a)) :
    ∃ t, Ready e (if a.finalized.toNat < current a then 24 else 22) t ∧
      Segment e s t (finalLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.config) ∧
      get t 3 = addr (a.out) ∧
      get t 7 = addr (a.validators) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (current a) ∧
      get t 2 = addr (0) ∧
      get t 11 = addr (flagsField a) ∧
      get t 8 = addr (a.finalized.toNat) := by
  let s15 := s
  have h15 : Ready e 15 s15 := h
  have b15 : s15.mem.read8 = s.mem.read8 := rfl
  have cpu15 : e.prog.evalInst (movZ 11 (if a.preset = .mainnet then 328 else 6984)) s15 = (put s15 11 (addr (if a.preset = .mainnet then 0x148 else 0x1b48))).advancePC := by
    rw [movZStep];cases a.preset <;> rfl
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by decide)
    (op:=movZ 11 (if a.preset = .mainnet then 328 else 6984)) rfl rfl rfl 11 (by decide) _ cpu15 [] (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
  have b16 : s16.mem.read8 = s.mem.read8 := by rw [m15]
  have cpu16 : e.prog.evalInst (.moveWide .W64 .MOVK (r 11) (if a.preset = .mainnet then 41 else 0) 16) s16 = (put s16 11 (addr (flagsOffset a.preset))).advancePC := by
    change (put s16 11 ((get s16 11 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x15];cases a.preset <;> rfl
  obtain ⟨s17,h17,p16,x16,r16,m16⟩ := register ha h16 (by decide)
    (op:=.moveWide .W64 .MOVK (r 11) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 11 (by decide) _ cpu16 [] (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have b17 : s17.mem.read8 = s.mem.read8 := by rw [m16];exact b16
  have cpu17 : e.prog.evalInst (.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) s17 = (put s17 11 (addr (flagsField a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 11) (r 0) (r 11)) s17 = _
    rw [addRegStep,r16 0 (by decide) (by decide),r15 0 (by decide) (by decide),g0,x16]
    exact congrArg (fun w => (put s17 11 w).advancePC) ((BitVec.ofNat_add (a.state) (flagsOffset a.preset)).symm)
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h17 (by decide)
    (op:=.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) rfl rfl rfl 11 (by decide) _ cpu17 [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  have b18 : s18.mem.read8 = s.mem.read8 := by rw [m17];exact b17
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := readAt ha h18 (by decide) 8 11 120 (by decide) rfl
    (inRead ha h18 (flagsSpan he (off:=120) (by decide)).fit (flagsSpan he (off:=120) (by decide)).rd)
    (by rw [x17];exact (BitVec.ofNat_add (flagsField a) 120).symm) (a.finalized.toNat) (by rw [b18];exact (read.read (Nat.zero_le _) (flagsSpan he (off:=120) (by decide)).toInput).trans he.final)
  have b19 : s19.mem.read8 = s.mem.read8 := by rw [m18];exact b18
  have cpu19 : e.prog.evalInst (movZ 2 0x0) s19 = (put s19 2 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s20,h20,p19,x19,r19,m19⟩ := register ha h19 (by decide)
    (op:=movZ 2 0x0) rfl rfl rfl 2 (by decide) _ cpu19 [] (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  have b20 : s20.mem.read8 = s.mem.read8 := by rw [m19];exact b19
  obtain ⟨s21,h21,p20,flags20,m20,r20⟩ := compareStep ha h20 (by decide) 8 4 rfl
  have b21 : s21.mem.read8 = s.mem.read8 := by rw [m20];exact b20
  obtain ⟨s22,h22,p21,m21,r21⟩ := branch ha h21 (by decide) (j:=24) .CC 12
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.finalized.toNat < current a)
    (by rw [flags20,subZero,r19 8 (by decide) (by decide),x18,r19 4 (by decide) (by decide),r18 4 (by decide) (by decide),r17 4 (by decide) (by decide),r16 4 (by decide) (by decide),r15 4 (by decide) (by decide),g4,addrVal a.finalized.toNat_lt,addrVal (currentLt a)])
  have b22 : s22.mem.read8 = s.mem.read8 := by rw [m21];exact b21
  exact ⟨_,
    h22,
    ((((((p15.join p16).join p17).join p18).join p19).join p20).join p21),
    b22,
    (by rw [r21 0, r20 0, r19 0 (by decide) (by decide), r18 0 (by decide) (by decide), r17 0 (by decide) (by decide), r16 0 (by decide) (by decide), r15 0 (by decide) (by decide), g0]),
    (by rw [r21 1, r20 1, r19 1 (by decide) (by decide), r18 1 (by decide) (by decide), r17 1 (by decide) (by decide), r16 1 (by decide) (by decide), r15 1 (by decide) (by decide), g1]),
    (by rw [r21 3, r20 3, r19 3 (by decide) (by decide), r18 3 (by decide) (by decide), r17 3 (by decide) (by decide), r16 3 (by decide) (by decide), r15 3 (by decide) (by decide), g3]),
    (by rw [r21 7, r20 7, r19 7 (by decide) (by decide), r18 7 (by decide) (by decide), r17 7 (by decide) (by decide), r16 7 (by decide) (by decide), r15 7 (by decide) (by decide), g7]),
    (by rw [r21 10, r20 10, r19 10 (by decide) (by decide), r18 10 (by decide) (by decide), r17 10 (by decide) (by decide), r16 10 (by decide) (by decide), r15 10 (by decide) (by decide), g10]),
    (by rw [r21 4, r20 4, r19 4 (by decide) (by decide), r18 4 (by decide) (by decide), r17 4 (by decide) (by decide), r16 4 (by decide) (by decide), r15 4 (by decide) (by decide), g4]),
    (by rw [r21 2, r20 2, x19]),
    (by rw [r21 11, r20 11, r19 11 (by decide) (by decide), r18 11 (by decide) (by decide), x17]),
    (by rw [r21 8, r20 8, r19 8 (by decide) (by decide), x18])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
