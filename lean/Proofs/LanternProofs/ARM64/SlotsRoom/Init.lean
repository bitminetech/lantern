import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Frame

namespace Lantern.ARM64.SlotsRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (if a.floor ≤ a.available then (backend e m a).floorOk t else (backend e m a).failed t) ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.first a .arm64) := by
  intro s  hs
  let s0 := s
  obtain ⟨h0,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨s4,h4,p0,v0,k0,m0⟩ := register ha h0 (by decide) (show (ops e a)[0]! = .adr true (r 5) (((delta e a).signExtend 64) <<< 12) from rfl) rfl rfl
    5 (by decide) (page s0.pc + ((delta e a).signExtend 64 <<< 12)) (by rfl)
    .none (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  obtain ⟨s8,h8,p4,v4,k4,m4⟩ := register ha h4 (by decide) (show (ops e a)[1]! = .addSubImm .W64 .ADD (r 5) (r 5) (offset a) false from rfl) rfl rfl
    5 (by decide) (addr a.table) (by
      rw [show e.prog.evalInst (.addSubImm .W64 .ADD (r 5) (r 5) (offset a) false) s4 =
          (put s4 5 (get s4 5 + (offset a).zeroExtend 64)).advancePC from addImm _ _ _ _ _, v0]
      apply congrArg (fun x => (put s4 5 x).advancePC)
      rw [show s0.pc = e.base from h0.pc.trans (BitVec.add_zero _)]
      rw [ha.1.reach,BitVec.add_comm (page e.base),BitVec.sub_add_cancel]
      unfold page offset
      generalize addr a.table = q
      rw [BitVec.add_eq_or_of_and_eq_zero]
      · apply BitVec.eq_of_getElem_eq
        intro i hi
        by_cases h : i < 12
        · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = false by
            revert hi h;revert i;decide]
          rfl
        · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = true by
            revert hi h;revert i;decide]
      · apply BitVec.eq_of_getElem_eq
        intro i hi
        by_cases h : i < 12
        · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = false by
            revert hi h;revert i;decide]
        · simp [BitVec.getElem_setWidth,h])
    .none (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  obtain ⟨s12,h12,p8,v8,k8,m8⟩ := readAt ha he h8 (by decide) 9 2 0 (by decide) rfl
    (he.scratchWord) (by rw [((k4 2 (by decide) (by decide)).trans ((k0 2 (by decide) (by decide)).trans arg2))];exact BitVec.add_zero _) (a.available) (he.scratchSize)
  obtain ⟨s16,h16,p12,v12,k12,m12⟩ := readAt ha he h12 (by decide) 10 3 0 (by decide) rfl
    (he.extraWord) (by rw [((k8 3 (by decide) (by decide)).trans ((k4 3 (by decide) (by decide)).trans ((k0 3 (by decide) (by decide)).trans arg3)))];exact BitVec.add_zero _) (a.floor) (he.floorEq)
  let s20 := flags s16 (addr (a.available)) (addr (a.floor))
  have h20 : Ready e m a 5 s20 := h16.flags _ _
  have p16 := one (t:=s20) ha h16 (by decide) (show (ops e a)[4]! = regOp .SUBS .xzr (r 9) (r 10) from rfl) rfl rfl
    (by rw [cmpStep,((k12 9 (by decide) (by decide)).trans v8),v12] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  by_cases ok : a.floor ≤ a.available
  · simp only [ite_eq_left ok]
    let s24 := s20.advancePC
    have h24 : Ready e m a 6 s24 := h20.inc
    have p20 := one (t:=s24) ha h20 (by decide) (show (ops e a)[5]! = .bCond .CC (272) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s20.pstate = false from (condCC (addr (a.available)) (addr (a.floor))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (he.availableLt),addrNat (he.floorLt)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
    have k20 : ∀ d, get s24 d = get s20 d := fun d => getPc s20 d _
    have m20 : s24.mem = s20.mem := memPC s20 _
    exact ⟨s24,⟨h24,
        ((k20 0).trans ((k12 0 (by decide) (by decide)).trans ((k8 0 (by decide) (by decide)).trans ((k4 0 (by decide) (by decide)).trans ((k0 0 (by decide) (by decide)).trans arg0))))),
        ((k20 4).trans ((k12 4 (by decide) (by decide)).trans ((k8 4 (by decide) (by decide)).trans ((k4 4 (by decide) (by decide)).trans ((k0 4 (by decide) (by decide)).trans arg4))))),
        ((k20 5).trans ((k12 5 (by decide) (by decide)).trans ((k8 5 (by decide) (by decide)).trans v4))),
        ((k20 9).trans ((k12 9 (by decide) (by decide)).trans v8)),
        ((k20 1).trans ((k12 1 (by decide) (by decide)).trans ((k8 1 (by decide) (by decide)).trans ((k4 1 (by decide) (by decide)).trans ((k0 1 (by decide) (by decide)).trans arg1))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m20.trans (m12.trans (m8.trans (m4.trans m0))))).trans mem⟩,
      (p0.join (p4.join (p8.join (p12.join (p16.join p20)))))⟩
  · simp only [ite_eq_right ok]
    let s292 := s20.setPC (s20.pc+(272))
    have h292 : Ready e m a 73 s292 := h20.hop (272) (j:=73) rfl
    have p20 := one (t:=s292) ha h20 (by decide) (show (ops e a)[5]! = .bCond .CC (272) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s20.pstate = true from (condCC (addr (a.available)) (addr (a.floor))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (he.availableLt),addrNat (he.floorLt)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
    have k20 : ∀ d, get s292 d = get s20 d := fun d => getPc s20 d _
    have m20 : s292.mem = s20.mem := memPC s20 _
    exact ⟨s292,⟨h292,
        (congrArg (fun b : Arm64.Memory => b.read8) (m20.trans (m12.trans (m8.trans (m4.trans m0))))).trans mem⟩,
      (p0.join (p4.join (p8.join (p12.join (p16.join p20)))))⟩

end Lantern.ARM64.SlotsRoom
