import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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

variable {acc : Nat}
def scratchLog (e : Env) (a : Args) : List Event := [
    ev e 14,
    ev e 15,
    ev e 16,
    ev e 17,
    ev e 18 (rd (field a+8) 8),
    ev e 19,
    ev e 20,
    ev e 21 (rd (a.scratch) 8),
    ev e 22,
    ev e 23]


theorem runScratch (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 14 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (used a))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g2 : get s 2 = addr (a.scratch)) :
    ∃ t, Ready e (if a.capacity < need a then 94 else 24) t ∧
      Segment e s t (scratchLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (entryAt a a.count) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 4 = addr (a.validators) ∧
      get t 10 = addr (field a) := by
  let s14 := s
  have h14 : Ready e 14 s14 := h
  have b14 : s14.mem.read8 = s.mem.read8 := rfl
  have cpu14 : e.prog.evalInst (.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) s14 = (put s14 5 (addr (entryAt a a.count))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) s14 = _
    rw [addRegStep,g0,g5]
    exact congrArg (fun w => (put s14 5 w).advancePC) (plusAddr (a.state) (used a) (entryAt a a.count) (by unfold entryAt used;omega))
  obtain ⟨s15,h15,p14,x14,r14,m14⟩ := register ha h14 (by decide)
    (op:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu14 [] (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩)
  have b15 : s15.mem.read8 = s.mem.read8 := by rw [m14]
  have cpu15 : e.prog.evalInst (movZ 10 (if a.preset = .mainnet then 296 else 4392)) s15 = (put s15 10 (addr ((GetTotalActiveBalance.validatorsOffset a.preset) % 65536))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by decide)
    (op:=movZ 10 (if a.preset = .mainnet then 296 else 4392)) rfl rfl rfl 10 (by decide) _ cpu15 [] (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
  have b16 : s16.mem.read8 = s.mem.read8 := by rw [m15];exact b15
  have cpu16 : e.prog.evalInst (.moveWide .W64 .MOVK (r 10) (if a.preset = .mainnet then 8 else 0) 16) s16 = (put s16 10 (addr (GetTotalActiveBalance.validatorsOffset a.preset))).advancePC := by
    change (put s16 10 ((get s16 10 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 8 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x15];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s17,h17,p16,x16,r16,m16⟩ := register ha h16 (by decide)
    (op:=.moveWide .W64 .MOVK (r 10) (if a.preset = .mainnet then 8 else 0) 16) rfl rfl rfl 10 (by decide) _ cpu16 [] (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have b17 : s17.mem.read8 = s.mem.read8 := by rw [m16];exact b16
  have cpu17 : e.prog.evalInst (.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) s17 = (put s17 10 (addr (field a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 10) (r 0) (r 10)) s17 = _
    rw [addRegStep,r16 0 (by decide) (by decide),r15 0 (by decide) (by decide),r14 0 (by decide) (by decide),g0,x16]
    exact congrArg (fun w => (put s17 10 w).advancePC) (plusAddr (a.state) (GetTotalActiveBalance.validatorsOffset a.preset) (field a) (by unfold field;omega))
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h17 (by decide)
    (op:=.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) rfl rfl rfl 10 (by decide) _ cpu17 [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  have b18 : s18.mem.read8 = s.mem.read8 := by rw [m17];exact b17
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := readAt ha h18 (by decide) 4 10 8 (by decide) rfl
    (inRead ha h18 (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd)
    (by rw [x17];apply plusAddr (y:=8);omega) (a.validators) (by rw [b18,orig];exact he.countValidators)
  have b19 : s19.mem.read8 = s.mem.read8 := by rw [m18];exact b18
  have cpu19 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 4) 61 60) s19 = (put s19 8 (addr (8*(a.validators)))).advancePC := by
    change (put s19 8 (get s19 4 <<< (3:Nat))).advancePC = _
    rw [x18,leftShift,Nat.mul_comm]
  obtain ⟨s20,h20,p19,x19,r19,m19⟩ := register ha h19 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 4) 61 60) rfl rfl rfl 8 (by decide) _ cpu19 [] (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  have b20 : s20.mem.read8 = s.mem.read8 := by rw [m19];exact b19
  have cpu20 : e.prog.evalInst (immOp .ADD 8 8 0x20) s20 = (put s20 8 (addr (need a))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x19];exact congrArg (fun w => (put s20 8 w).advancePC) (plusAddr (8*(a.validators)) (32) (need a) (by unfold need;omega))
  obtain ⟨s21,h21,p20,x20,r20,m20⟩ := register ha h20 (by decide)
    (op:=immOp .ADD 8 8 0x20) rfl rfl rfl 8 (by decide) _ cpu20 [] (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have b21 : s21.mem.read8 = s.mem.read8 := by rw [m20];exact b20
  obtain ⟨s22,h22,p21,x21,r21,m21⟩ := readAt ha h21 (by decide) 7 2 0 (by decide) rfl
    (inRead ha h21 (scratchSpan he).fit (scratchSpan he).rd)
    (by rw [r20 2 (by decide) (by decide),r19 2 (by decide) (by decide),r18 2 (by decide) (by decide),r17 2 (by decide) (by decide),r16 2 (by decide) (by decide),r15 2 (by decide) (by decide),r14 2 (by decide) (by decide),g2];exact BitVec.add_zero _) (a.capacity) (by rw [b21,orig];exact he.capacity)
  have b22 : s22.mem.read8 = s.mem.read8 := by rw [m21];exact b21
  obtain ⟨s23,h23,p22,flags22,m22,r22⟩ := compareStep ha h22 (by decide) 7 8 rfl
  have b23 : s23.mem.read8 = s.mem.read8 := by rw [m22];exact b22
  obtain ⟨s24,h24,p23,m23,r23⟩ := branch ha h23 (by decide) (j:=94) .CC 284
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.capacity < need a)
    (by rw [flags22,subZero,x21,r21 8 (by decide) (by decide),x20,addrVal (capLt he),addrVal (needLt he)])
  have b24 : s24.mem.read8 = s.mem.read8 := by rw [m23];exact b23
  exact ⟨_,
    h24,
    (((((((((p14.join p15).join p16).join p17).join p18).join p19).join p20).join p21).join p22).join p23),
    b24,
    (by rw [r23 0, r22 0, r21 0 (by decide) (by decide), r20 0 (by decide) (by decide), r19 0 (by decide) (by decide), r18 0 (by decide) (by decide), r17 0 (by decide) (by decide), r16 0 (by decide) (by decide), r15 0 (by decide) (by decide), r14 0 (by decide) (by decide), g0]),
    (by rw [r23 3, r22 3, r21 3 (by decide) (by decide), r20 3 (by decide) (by decide), r19 3 (by decide) (by decide), r18 3 (by decide) (by decide), r17 3 (by decide) (by decide), r16 3 (by decide) (by decide), r15 3 (by decide) (by decide), r14 3 (by decide) (by decide), g3]),
    (by rw [r23 5, r22 5, r21 5 (by decide) (by decide), r20 5 (by decide) (by decide), r19 5 (by decide) (by decide), r18 5 (by decide) (by decide), r17 5 (by decide) (by decide), r16 5 (by decide) (by decide), r15 5 (by decide) (by decide), x14]),
    (by rw [r23 6, r22 6, r21 6 (by decide) (by decide), r20 6 (by decide) (by decide), r19 6 (by decide) (by decide), r18 6 (by decide) (by decide), r17 6 (by decide) (by decide), r16 6 (by decide) (by decide), r15 6 (by decide) (by decide), r14 6 (by decide) (by decide), g6]),
    (by rw [r23 11, r22 11, r21 11 (by decide) (by decide), r20 11 (by decide) (by decide), r19 11 (by decide) (by decide), r18 11 (by decide) (by decide), r17 11 (by decide) (by decide), r16 11 (by decide) (by decide), r15 11 (by decide) (by decide), r14 11 (by decide) (by decide), g11]),
    (by rw [r23 4, r22 4, r21 4 (by decide) (by decide), r20 4 (by decide) (by decide), r19 4 (by decide) (by decide), x18]),
    (by rw [r23 10, r22 10, r21 10 (by decide) (by decide), r20 10 (by decide) (by decide), r19 10 (by decide) (by decide), r18 10 (by decide) (by decide), x17])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
