import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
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

def startLog (e : Env) (a : Args) : List Event := [
    ev e 17 (rd (field a+0) 8),
    ev e 18,
    ev e 19,
    ev e 20 (wr (a.out+0) 8),
    ev e 21 (wr (a.out+8) 8),
    ev e 22,
    ev e 23 (wr (a.out+16) 8),
    ev e 24,
    ev e 25 (wr (a.out+24) 8),
    ev e 26 (wr (a.out+32) 8)]


theorem runStart (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 17 s) (orig : Bank m a (0) s.mem.read8)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.first))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (field a))
    (g2 : get s 2 = addr (count a)) :
    ∃ t, Ready e 27 t ∧
      Segment e s t (startLog e a) ∧
      Bank m a (5) t.mem.read8 ∧
      get t 0 = addr (source a 0) ∧
      get t 1 = addr (a.first) ∧
      get t 2 = addr (count a) ∧
      get t 3 = addr (a.out) := by
  let s17 := s
  have h17 : Ready e 17 s17 := h
  have b17 : Bank m a (0) s17.mem.read8 := orig
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := readAt ha h17 (by decide) 4 5 0 (by decide) rfl
    (inRead ha h17 (fieldSpan he 0 (.inl rfl)).fit (fieldSpan he 0 (.inl rfl)).rd)
    (by rw [g5];exact BitVec.add_zero _) (a.offset) ((b17.read he (fieldSpan he 0 (.inl rfl))).trans he.start)
  have b18 : Bank m a (0) s18.mem.read8 := by rw [m17];exact b17
  have cpu18 : e.prog.evalInst (.addSubShift .W64 .ADD (r 0) (r 0) (r 4) .LSL 0) s18 = (put s18 0 (addr (source a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 4)) s18 = _
    rw [addRegStep,r17 0 (by decide) (by decide),g0,x17]
    exact congrArg (fun w => (put s18 0 w).advancePC) ((BitVec.ofNat_add a.state a.offset).symm)
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := register ha h18 (by decide)
    (op:=.addSubShift .W64 .ADD (r 0) (r 0) (r 4) .LSL 0) rfl rfl rfl 0 (by decide) _ cpu18 [] (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩)
  have b19 : Bank m a (0) s19.mem.read8 := by rw [m18];exact b18
  have cpu19 : e.prog.evalInst (.addSubShift .W64 .ADD (r 4) (r 1) (r 2) .LSL 0) s19 = (put s19 4 (addr (a.first+count a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 4) (r 1) (r 2)) s19 = _
    rw [addRegStep,r18 1 (by decide) (by decide),r17 1 (by decide) (by decide),g1,r18 2 (by decide) (by decide),r17 2 (by decide) (by decide),g2]
    exact congrArg (fun w => (put s19 4 w).advancePC) ((BitVec.ofNat_add a.first (count a)).symm)
  obtain ⟨s20,h20,p19,x19,r19,m19⟩ := register ha h19 (by decide)
    (op:=.addSubShift .W64 .ADD (r 4) (r 1) (r 2) .LSL 0) rfl rfl rfl 4 (by decide) _ cpu19 [] (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  have b20 : Bank m a (0) s20.mem.read8 := by rw [m19];exact b19
  obtain ⟨s21,h21,p20,wr20,r20⟩ := publish ha h20 (by decide)
    (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr 4 3 0 rfl
    (by rw [r19 3 (by decide) (by decide),r18 3 (by decide) (by decide),r17 3 (by decide) (by decide),g3];exact BitVec.add_zero _) (v:=a.first+count a) (headerLt b20.ok 0) (show get s20 4 = addr (a.first+count a) from x19)
  have b21 := b20.head he (by decide) wr20
  obtain ⟨s22,h22,p21,wr21,r21⟩ := publish ha h21 (by decide)
    (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr 2 3 8 rfl
    (by rw [r20 3,r19 3 (by decide) (by decide),r18 3 (by decide) (by decide),r17 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.out) 8).symm) (v:=count a) (headerLt b21.ok 1) (show get s21 2 = addr (count a) from (by rw [r20 2, r19 2 (by decide) (by decide), r18 2 (by decide) (by decide), r17 2 (by decide) (by decide), g2]))
  have b22 := b21.head he (by decide) wr21
  have cpu22 : e.prog.evalInst (movZ 4 (if a.preset = .mainnet then 0x318 else 216)) s22 = (put s22 4 (addr (listBytes a.preset))).advancePC := by
    rw [movZStep];unfold listBytes maxCount;cases a.preset <;> rfl
  obtain ⟨s23,h23,p22,x22,r22,m22⟩ := register ha h22 (by decide)
    (op:=movZ 4 (if a.preset = .mainnet then 0x318 else 216)) rfl rfl rfl 4 (by decide) _ cpu22 [] (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  have b23 : Bank m a (2) s23.mem.read8 := by rw [m22];exact b22
  obtain ⟨s24,h24,p23,wr23,r23⟩ := publish ha h23 (by decide)
    (outSpan he (off:=16) (by decide) (by decide)).fit (outSpan he (off:=16) (by decide) (by decide)).wr 4 3 16 rfl
    (by rw [r22 3 (by decide) (by decide),r21 3,r20 3,r19 3 (by decide) (by decide),r18 3 (by decide) (by decide),r17 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.out) 16).symm) (v:=listBytes a.preset) (headerLt b23.ok 2) (show get s23 4 = addr (listBytes a.preset) from x22)
  have b24 := b23.head he (by decide) wr23
  have cpu24 : e.prog.evalInst (movZ 4 0x18) s24 = (put s24 4 (addr (24))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s25,h25,p24,x24,r24,m24⟩ := register ha h24 (by decide)
    (op:=movZ 4 0x18) rfl rfl rfl 4 (by decide) _ cpu24 [] (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have b25 : Bank m a (3) s25.mem.read8 := by rw [m24];exact b24
  obtain ⟨s26,h26,p25,wr25,r25⟩ := publish ha h25 (by decide)
    (outSpan he (off:=24) (by decide) (by decide)).fit (outSpan he (off:=24) (by decide) (by decide)).wr 4 3 24 rfl
    (by rw [r24 3 (by decide) (by decide),r23 3,r22 3 (by decide) (by decide),r21 3,r20 3,r19 3 (by decide) (by decide),r18 3 (by decide) (by decide),r17 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.out) 24).symm) (v:=24) (headerLt b25.ok 3) (show get s25 4 = addr (24) from x24)
  have b26 := b25.head he (by decide) wr25
  obtain ⟨s27,h27,p26,wr26,r26⟩ := publish ha h26 (by decide)
    (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr 2 3 32 rfl
    (by rw [r25 3,r24 3 (by decide) (by decide),r23 3,r22 3 (by decide) (by decide),r21 3,r20 3,r19 3 (by decide) (by decide),r18 3 (by decide) (by decide),r17 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.out) 32).symm) (v:=count a) (headerLt b26.ok 4) (show get s26 2 = addr (count a) from (by rw [r25 2, r24 2 (by decide) (by decide), r23 2, r22 2 (by decide) (by decide), r21 2, r20 2, r19 2 (by decide) (by decide), r18 2 (by decide) (by decide), r17 2 (by decide) (by decide), g2]))
  have b27 := b26.head he (by decide) wr26
  exact ⟨_,
    h27,
    (((((((((p17.join p18).join p19).join p20).join p21).join p22).join p23).join p24).join p25).join p26),
    b27,
    (by rw [r26 0, r25 0, r24 0 (by decide) (by decide), r23 0, r22 0 (by decide) (by decide), r21 0, r20 0, r19 0 (by decide) (by decide), x18]),
    (by rw [r26 1, r25 1, r24 1 (by decide) (by decide), r23 1, r22 1 (by decide) (by decide), r21 1, r20 1, r19 1 (by decide) (by decide), r18 1 (by decide) (by decide), r17 1 (by decide) (by decide), g1]),
    (by rw [r26 2, r25 2, r24 2 (by decide) (by decide), r23 2, r22 2 (by decide) (by decide), r21 2, r20 2, r19 2 (by decide) (by decide), r18 2 (by decide) (by decide), r17 2 (by decide) (by decide), g2]),
    (by rw [r26 3, r25 3, r24 3 (by decide) (by decide), r23 3, r22 3 (by decide) (by decide), r21 3, r20 3, r19 3 (by decide) (by decide), r18 3 (by decide) (by decide), r17 3 (by decide) (by decide), g3])⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
