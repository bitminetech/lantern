import LanternProofs.PayloadIndexArithmetic
import LanternProofs.ARM64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.GetIndexedPayloadAttestation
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
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def setupLog (e : Env) (_a : Args) : List Event := [
    ev e 15,
    ev e 16,
    ev e 17,
    ev e 18,
    ev e 19,
    ev e 20,
    ev e 21,
    ev e 22,
    ev e 23,
    ev e 24,
    ev e 25]


theorem runSetup (ha : admitted e m a) (he : Entry m a)
    (hit : available a)
    (h : Ready e 15 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.vote))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (a.requested))
    (g7 : get s 7 = addr (delta a)) :
    ∃ t, Ready e 26 t ∧
      Segment e s t (setupLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (seat a (0)) ∧
      get t 1 = addr (maskAddr a 0) ∧
      get t 2 = addr (cell a (selected a (0)).length) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (groups a.preset-0) := by
  let s15 := s
  have h15 : Ready e 15 s15 := h
  have b15 : s15.mem.read8 = s.mem.read8 := rfl
  have cpu15 : e.prog.evalInst (.bitfield .W64 .UBFM (r 7) (r 7) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) s15 = (put s15 7 (addr (highPart a))).advancePC := by
    have mv : e.prog.evalInst (.bitfield .W64 .UBFM (r 7) (r 7) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) s15 = (put s15 7 (get s15 7 <<< GetIndexForNewBuilder.log2SlotsPerEpoch a.preset)).advancePC := by
      generalize a.preset = pr
      cases pr <;> rfl
    rw [mv,g7];exact congrArg (fun w => (put s15 7 w).advancePC) (highEq a)
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by decide)
    (op:=.bitfield .W64 .UBFM (r 7) (r 7) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) rfl rfl rfl 7 (by decide) _ cpu15 [] (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
  have b16 : s16.mem.read8 = s.mem.read8 := by rw [m15]
  have cpu16 : e.prog.evalInst (.logicalImm .W64 .AND (r 4) (r 4) (if a.preset = .mainnet then 31 else 7)) s16 = (put s16 4 (addr (lowPart a))).advancePC := by
    have mv : e.prog.evalInst (.logicalImm .W64 .AND (r 4) (r 4) (if a.preset = .mainnet then 31 else 7)) s16 = (put s16 4 (get s16 4 &&& addr (slotsPerEpoch a.preset-1))).advancePC := by
      generalize a.preset = pr
      cases pr <;> rfl
    rw [mv,r15 4 (by decide) (by decide),g4];exact congrArg (fun w => (put s16 4 w).advancePC) (lowEq a)
  obtain ⟨s17,h17,p16,x16,r16,m16⟩ := register ha h16 (by decide)
    (op:=.logicalImm .W64 .AND (r 4) (r 4) (if a.preset = .mainnet then 31 else 7)) rfl rfl rfl 4 (by decide) _ cpu16 [] (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have b17 : s17.mem.read8 = s.mem.read8 := by rw [m16];exact b16
  have cpu17 : e.prog.evalInst (.addSubShift .W64 .ADD (r 7) (r 7) (r 4) .LSL 0) s17 = (put s17 7 (addr (index a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 7) (r 7) (r 4)) s17 = _
    rw [addRegStep,r16 7 (by decide) (by decide),x15,x16]
    exact congrArg (fun w => (put s17 7 w).advancePC) (joinEq he hit)
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h17 (by decide)
    (op:=.addSubShift .W64 .ADD (r 7) (r 7) (r 4) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu17 [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  have b18 : s18.mem.read8 = s.mem.read8 := by rw [m17];exact b17
  have cpu18 : e.prog.evalInst (.bitfield .W64 .UBFM (r 7) (r 7) (if a.preset = .mainnet then 52 else 57) (if a.preset = .mainnet then 51 else 56)) s18 = (put s18 7 (addr (index a * width a.preset))).advancePC := by
    have mv : e.prog.evalInst (.bitfield .W64 .UBFM (r 7) (r 7) (if a.preset = .mainnet then 52 else 57) (if a.preset = .mainnet then 51 else 56)) s18 = (put s18 7 (get s18 7 <<< Lantern.Reference.GetPtc.shift a.preset)).advancePC := by
      generalize a.preset = pr
      cases pr <;> rfl
    rw [mv,x17];exact congrArg (fun w => (put s18 7 w).advancePC) (Lantern.Reference.GetPtc.scaleEq (query a) (index a))
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := register ha h18 (by decide)
    (op:=.bitfield .W64 .UBFM (r 7) (r 7) (if a.preset = .mainnet then 52 else 57) (if a.preset = .mainnet then 51 else 56)) rfl rfl rfl 7 (by decide) _ cpu18 [] (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩)
  have b19 : s19.mem.read8 = s.mem.read8 := by rw [m18];exact b18
  have cpu19 : e.prog.evalInst (movZ 5 (if a.preset = .mainnet then 55104 else 11592)) s19 = (put s19 5 (addr ((GetPtc.start a.preset) % 65536))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s20,h20,p19,x19,r19,m19⟩ := register ha h19 (by decide)
    (op:=movZ 5 (if a.preset = .mainnet then 55104 else 11592)) rfl rfl rfl 5 (by decide) _ cpu19 [] (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  have b20 : s20.mem.read8 = s.mem.read8 := by rw [m19];exact b19
  have cpu20 : e.prog.evalInst (.moveWide .W64 .MOVK (r 5) (if a.preset = .mainnet then 41 else 0) 16) s20 = (put s20 5 (addr (GetPtc.start a.preset))).advancePC := by
    change (put s20 5 ((get s20 5 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x19];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s21,h21,p20,x20,r20,m20⟩ := register ha h20 (by decide)
    (op:=.moveWide .W64 .MOVK (r 5) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 5 (by decide) _ cpu20 [] (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have b21 : s21.mem.read8 = s.mem.read8 := by rw [m20];exact b20
  have cpu21 : e.prog.evalInst (.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) s21 = (put s21 5 (addr (a.state+GetPtc.start a.preset))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) s21 = _
    rw [addRegStep,r20 0 (by decide) (by decide),r19 0 (by decide) (by decide),r18 0 (by decide) (by decide),r17 0 (by decide) (by decide),r16 0 (by decide) (by decide),r15 0 (by decide) (by decide),g0,x20]
    exact congrArg (fun w => (put s21 5 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s22,h22,p21,x21,r21,m21⟩ := register ha h21 (by decide)
    (op:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu21 [] (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
  have b22 : s22.mem.read8 = s.mem.read8 := by rw [m21];exact b21
  have cpu22 : e.prog.evalInst (.addSubShift .W64 .ADD (r 5) (r 5) (r 7) .LSL 0) s22 = (put s22 5 (addr (seat a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 5) (r 5) (r 7)) s22 = _
    rw [addRegStep,x21,r21 7 (by decide) (by decide),r20 7 (by decide) (by decide),r19 7 (by decide) (by decide),x18]
    exact congrArg (fun w => (put s22 5 w).advancePC) (plusAddr _ _ _ (by simp [seat,GetPtc.row,query]))
  obtain ⟨s23,h23,p22,x22,r22,m22⟩ := register ha h22 (by decide)
    (op:=.addSubShift .W64 .ADD (r 5) (r 5) (r 7) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu22 [] (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  have b23 : s23.mem.read8 = s.mem.read8 := by rw [m22];exact b22
  have cpu23 : e.prog.evalInst (.logicalShift .W64 .ORR (r 0) .xzr (r 5) .LSL 0) s23 = (put s23 0 (addr (seat a 0))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 0) .xzr (r 5) .LSL 0) s23 = (put s23 0 (get s23 5)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s23.readReg64 .xzr = 0#64 from rfl]
    rw [mv,x22]
  obtain ⟨s24,h24,p23,x23,r23,m23⟩ := register ha h23 (by decide)
    (op:=.logicalShift .W64 .ORR (r 0) .xzr (r 5) .LSL 0) rfl rfl rfl 0 (by decide) _ cpu23 [] (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩)
  have b24 : s24.mem.read8 = s.mem.read8 := by rw [m23];exact b23
  have cpu24 : e.prog.evalInst (immOp .ADD 2 3 0xa8) s24 = (put s24 2 (addr (a.out+168))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r23 3 (by decide) (by decide),r22 3 (by decide) (by decide),r21 3 (by decide) (by decide),r20 3 (by decide) (by decide),r19 3 (by decide) (by decide),r18 3 (by decide) (by decide),r17 3 (by decide) (by decide),r16 3 (by decide) (by decide),r15 3 (by decide) (by decide),g3];exact congrArg (fun w => (put s24 2 w).advancePC) (plusAddr _ 168 _ rfl)
  obtain ⟨s25,h25,p24,x24,r24,m24⟩ := register ha h24 (by decide)
    (op:=immOp .ADD 2 3 0xa8) rfl rfl rfl 2 (by decide) _ cpu24 [] (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have b25 : s25.mem.read8 = s.mem.read8 := by rw [m24];exact b24
  have cpu25 : e.prog.evalInst (movZ 6 (if a.preset = .mainnet then 8 else 1)) s25 = (put s25 6 (addr (groups a.preset))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s26,h26,p25,x25,r25,m25⟩ := register ha h25 (by decide)
    (op:=movZ 6 (if a.preset = .mainnet then 8 else 1)) rfl rfl rfl 6 (by decide) _ cpu25 [] (Event.mk.injEq .. |>.mpr ⟨h25.pc,h25.sp,rfl,rfl⟩)
  have b26 : s26.mem.read8 = s.mem.read8 := by rw [m25];exact b25
  exact ⟨_,
    h26,
    ((((((((((p15.join p16).join p17).join p18).join p19).join p20).join p21).join p22).join p23).join p24).join p25),
    b26,
    (by rw [r25 0 (by decide) (by decide),r24 0 (by decide) (by decide),x23]),
    (by rw [r25 1 (by decide) (by decide),r24 1 (by decide) (by decide),r23 1 (by decide) (by decide),r22 1 (by decide) (by decide),r21 1 (by decide) (by decide),r20 1 (by decide) (by decide),r19 1 (by decide) (by decide),r18 1 (by decide) (by decide),r17 1 (by decide) (by decide),r16 1 (by decide) (by decide),r15 1 (by decide) (by decide),g1];rfl),
    (by rw [r25 2 (by decide) (by decide),x24];rfl),
    (by rw [r25 3 (by decide) (by decide), r24 3 (by decide) (by decide), r23 3 (by decide) (by decide), r22 3 (by decide) (by decide), r21 3 (by decide) (by decide), r20 3 (by decide) (by decide), r19 3 (by decide) (by decide), r18 3 (by decide) (by decide), r17 3 (by decide) (by decide), r16 3 (by decide) (by decide), r15 3 (by decide) (by decide), g3]),
    (by rw [x25];rfl)⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
