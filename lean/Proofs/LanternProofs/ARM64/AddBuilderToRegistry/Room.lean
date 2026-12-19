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

def roomLog (e : Env) (a : Args) : List Event := [
    ev e 17,
    ev e 18,
    ev e 19,
    ev e 20 (rd (stop a) 8),
    ev e 21,
    ev e 22,
    ev e 23,
    ev e 24]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 17 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.version))
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g7 : get s 7 = addr (field a))
    (g8 : get s 8 = addr (pos a a.count)) :
    ∃ t, Ready e (if gap a < 96 then 92 else 25) t ∧
      Segment e s t (roomLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.version) ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 7 = addr (field a) ∧
      get t 8 = addr (pos a a.count) := by
  let s17 := s
  have h17 : Ready e 17 s17 := h
  have b17 : s17.mem.read8 = m := orig
  have cpu17 : e.prog.evalInst (movZ 10 (if a.preset = .mainnet then 0xd710 else 11544)) s17 = (put s17 10 (addr ((if a.preset = .mainnet then 0xd710 else 11544)))).advancePC := by
    rw [movZStep];cases a.preset <;> rfl
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h17 (by decide)
    (op:=movZ 10 (if a.preset = .mainnet then 0xd710 else 11544)) rfl rfl rfl 10 (by decide) _ cpu17 [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  have b18 : s18.mem.read8 = m := by rw [m17];exact b17
  have cpu18 : e.prog.evalInst (.moveWide .W64 .MOVK (r 10) (if a.preset = .mainnet then 41 else 0) 16) s18 = (put s18 10 (addr (lastField a.preset))).advancePC := by
    change (put s18 10 ((get s18 10 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x17];cases a.preset <;> rfl
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := register ha h18 (by decide)
    (op:=.moveWide .W64 .MOVK (r 10) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 10 (by decide) _ cpu18 [] (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩)
  have b19 : s19.mem.read8 = m := by rw [m18];exact b18
  have cpu19 : e.prog.evalInst (.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) s19 = (put s19 10 (addr (stop a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 10) (r 0) (r 10)) s19 = _
    rw [addRegStep,r18 0 (by decide) (by decide),r17 0 (by decide) (by decide),g0,x18,show ∀ u v, addr u + addr v = addr (u+v) from fun u v => (BitVec.ofNat_add _ _).symm];rfl
  obtain ⟨s20,h20,p19,x19,r19,m19⟩ := register ha h19 (by decide)
    (op:=.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) rfl rfl rfl 10 (by decide) _ cpu19 [] (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  have b20 : s20.mem.read8 = m := by rw [m19];exact b19
  obtain ⟨s21,h21,p20,x20,r20,m20⟩ := readAt ha h20 (by decide) 10 10 0 (by decide) rfl
    (inRead ha h20 (endSpan he).fit (endSpan he).rd)
    (by rw [x19];exact BitVec.add_zero _) (a.endOffset) (by rw [b20];exact he.stop)
  have b21 : s21.mem.read8 = m := by rw [m20];exact b20
  have cpu21 : e.prog.evalInst (.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) s21 = (put s21 10 (addr (a.state+a.endOffset))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 10) (r 0) (r 10)) s21 = _
    rw [addRegStep,r20 0 (by decide) (by decide),r19 0 (by decide) (by decide),r18 0 (by decide) (by decide),r17 0 (by decide) (by decide),g0,x20,show ∀ u v, addr u + addr v = addr (u+v) from fun u v => (BitVec.ofNat_add _ _).symm]
  obtain ⟨s22,h22,p21,x21,r21,m21⟩ := register ha h21 (by decide)
    (op:=.addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0) rfl rfl rfl 10 (by decide) _ cpu21 [] (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
  have b22 : s22.mem.read8 = m := by rw [m21];exact b21
  have cpu22 : e.prog.evalInst (.addSubShift .W64 .SUB (r 10) (r 10) (r 8) .LSL 0) s22 = (put s22 10 (addr (gap a))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 10) (r 10) (r 8)) s22 = _
    rw [subRegStep,x21,r21 8 (by decide) (by decide),r20 8 (by decide) (by decide),r19 8 (by decide) (by decide),r18 8 (by decide) (by decide),r17 8 (by decide) (by decide),g8,gapSub he]
  obtain ⟨s23,h23,p22,x22,r22,m22⟩ := register ha h22 (by decide)
    (op:=.addSubShift .W64 .SUB (r 10) (r 10) (r 8) .LSL 0) rfl rfl rfl 10 (by decide) _ cpu22 [] (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  have b23 : s23.mem.read8 = m := by rw [m22];exact b22
  obtain ⟨s24,h24,p23,flags23,m23,r23⟩ := compare96 ha h23
  have b24 : s24.mem.read8 = m := by rw [m23];exact b23
  obtain ⟨s25,h25,p24,m24,r24⟩ := branch ha h24 (by decide) (j:=92) .CC 272
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (gap a < 96)
    (by
      rw [flags23,x22]
      simp only [ConditionHolds,subC,addrVal (gapLt he),Bool.not_eq_true',decide_eq_false_iff_not];simp)
  have b25 : s25.mem.read8 = m := by rw [m24];exact b24
  exact ⟨_,
    h25,
    (((((((p17.join p18).join p19).join p20).join p21).join p22).join p23).join p24),
    b25,
    (by rw [r24 0, r23 0, r22 0 (by decide) (by decide), r21 0 (by decide) (by decide), r20 0 (by decide) (by decide), r19 0 (by decide) (by decide), r18 0 (by decide) (by decide), r17 0 (by decide) (by decide), g0]),
    (by rw [r24 1, r23 1, r22 1 (by decide) (by decide), r21 1 (by decide) (by decide), r20 1 (by decide) (by decide), r19 1 (by decide) (by decide), r18 1 (by decide) (by decide), r17 1 (by decide) (by decide), g1]),
    (by rw [r24 2, r23 2, r22 2 (by decide) (by decide), r21 2 (by decide) (by decide), r20 2 (by decide) (by decide), r19 2 (by decide) (by decide), r18 2 (by decide) (by decide), r17 2 (by decide) (by decide), g2]),
    (by rw [r24 3, r23 3, r22 3 (by decide) (by decide), r21 3 (by decide) (by decide), r20 3 (by decide) (by decide), r19 3 (by decide) (by decide), r18 3 (by decide) (by decide), r17 3 (by decide) (by decide), g3]),
    (by rw [r24 4, r23 4, r22 4 (by decide) (by decide), r21 4 (by decide) (by decide), r20 4 (by decide) (by decide), r19 4 (by decide) (by decide), r18 4 (by decide) (by decide), r17 4 (by decide) (by decide), g4]),
    (by rw [r24 5, r23 5, r22 5 (by decide) (by decide), r21 5 (by decide) (by decide), r20 5 (by decide) (by decide), r19 5 (by decide) (by decide), r18 5 (by decide) (by decide), r17 5 (by decide) (by decide), g5]),
    (by rw [r24 7, r23 7, r22 7 (by decide) (by decide), r21 7 (by decide) (by decide), r20 7 (by decide) (by decide), r19 7 (by decide) (by decide), r18 7 (by decide) (by decide), r17 7 (by decide) (by decide), g7]),
    (by rw [r24 8, r23 8, r22 8 (by decide) (by decide), r21 8 (by decide) (by decide), r20 8 (by decide) (by decide), r19 8 (by decide) (by decide), r18 8 (by decide) (by decide), r17 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
