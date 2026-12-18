import LanternProofs.ARM64.ConsolidationUpdate.Select

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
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


open ChurnQueue (Input)
theorem addrDiff {d f : Nat} (le : f ≤ d) : addr d - addr f = addr (d-f) := by
  have z : addr (d-f) + addr f = addr d := by rw [addr,addr,← BitVec.ofNat_add,Nat.sub_add_cancel le]
  exact (congrArg (fun y => y - addr f) z.symm).trans (BitVec.add_sub_cancel _ _)

theorem addrZero {d : Nat} (fit : d < 2^64) : addr d = 0#64 ↔ d = 0 := by
  rw [← BitVec.toNat_inj,natAddr fit];rfl

theorem divide (ha : admitted e m a) (h : Data e m a s 28)
    (b : (x m a).Bounded) (av : get s 6 = addr (x m a).available)
    (gt : (x m a).available < (x m a).amount) (nz : (x m a).rate ≠ 0) :
    ∃ t, Data e m a t 32 ∧ Segment e s t [ev e 28,ev e 29,ev e 30,ev e 31] ∧
      get t 10 = addr (x m a).more ∧ get t 3 = get s 3 ∧ get t 6 = get s 6 := by
  let y := x m a
  let d := y.amount - y.available
  have hd : d ≥ 1 := Nat.sub_pos_of_lt gt
  have hi : d-1 < 2^64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le d 1) (Nat.sub_le _ _)) b.amount
  let s28 := s
  have h28 : Ready e 28 s28 := h.ready
  have cpu28 : e.prog.evalInst (regOp .SUB (r 10) (r 1) (r 6)) s28 = (put s28 10 (addr d)).advancePC := by
    rw [subRegStep,show get s28 1 = _ from h.amount,show get s28 6 = _ from av,addrDiff gt.le]
  obtain ⟨s29,h29,w28,z28,r28,m28⟩ := register ha h28 (by decide)
    (op:=regOp .SUB (r 10) (r 1) (r 6)) rfl rfl rfl 10 (by decide) _ cpu28 [] (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have cpu29 : e.prog.evalInst (immOp .SUB 10 10 1) s29 = (put s29 10 (addr (d-1))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 10 10 1) s29 = (put s29 10 (get s29 10 - 1#64)).advancePC := by
      simp only [Program.evalInst,immOp,execInstWithSvc,evalAddSub,State.writeReg,State.readReg]
      exact congrArg (fun v => (put s29 10 v).advancePC) (subResult (get s29 10) 1)
    rw [step,z28]
    exact congrArg (fun v => (put s29 10 v).advancePC) (addrDiff hd)
  obtain ⟨s30,h30,w29,z29,r29,m29⟩ := register ha h29 (by decide)
    (op:=immOp .SUB 10 10 1) rfl rfl rfl 10 (by decide) _ cpu29 [] (Event.mk.injEq .. |>.mpr ⟨h29.pc,h29.sp,rfl,rfl⟩)
  have cpu30 : e.prog.evalInst (.dataProc2 .W64 .UDIV (r 10) (r 10) (r 2)) s30 = (put s30 10 (addr ((d-1)/y.rate))).advancePC := by
    change (put s30 10 (if get s30 2 == 0#64 then 0#64 else get s30 10 / get s30 2)).advancePC = _
    have nr := mt (addrZero b.rate).mp nz
    rw [r29 2 (by decide) (by decide),r28 2 (by decide) (by decide),show get s28 2 = _ from h.rate,
      beq_eq_false_iff_ne.mpr nr,ite_eq_right (by decide),z29]
    have eq : addr (d-1) / addr y.rate = addr ((d-1)/y.rate) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv,natAddr hi,natAddr (show y.rate < 2^64 from b.rate),
        natAddr (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)]
    rw [show (x m a).rate = y.rate from rfl,eq]
  obtain ⟨s31,h31,w30,z30,r30,m30⟩ := register ha h30 (by decide)
    (op:=.dataProc2 .W64 .UDIV (r 10) (r 10) (r 2)) rfl rfl rfl 10 (by decide) _ cpu30 [] (Event.mk.injEq .. |>.mpr ⟨h30.pc,h30.sp,rfl,rfl⟩)
  have cpu31 : e.prog.evalInst (immOp .ADD 10 10 1) s31 = (put s31 10 (addr (x m a).more)).advancePC := by
    rw [lantern_app_store_slot.addOneStep,z30]
    exact congrArg (fun v => (put s31 10 v).advancePC) (BitVec.ofNat_add ((d-1)/y.rate) 1).symm
  obtain ⟨s32,h32,w31,z31,r31,m31⟩ := register ha h31 (by decide)
    (op:=immOp .ADD 10 10 1) rfl rfl rfl 10 (by decide) _ cpu31 [] (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩)
  exact ⟨s32,h.carry h32 (((m31.trans m30).trans m29).trans m28) (fun j hj => by rw [r31 j (by omega) (by omega),r30 j (by omega) (by omega),r29 j (by omega) (by omega),r28 j (by omega) (by omega)]),
    w28.join (w29.join (w30.join (w31))),z31,by rw [r31 3 (by decide) (by decide), r30 3 (by decide) (by decide), r29 3 (by decide) (by decide), r28 3 (by decide) (by decide)],by rw [r31 6 (by decide) (by decide), r30 6 (by decide) (by decide), r29 6 (by decide) (by decide), r28 6 (by decide) (by decide)]⟩

end Lantern.Proofs.ARM64.ConsolidationUpdate
