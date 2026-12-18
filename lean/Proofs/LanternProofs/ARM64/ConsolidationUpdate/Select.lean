import LanternProofs.ARM64.ConsolidationUpdate.Queue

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
theorem natAddr {b : Nat} (h : b < 2^64) : (addr b).toNat = b := Nat.mod_eq_of_lt h

theorem select (ha : admitted e m a) (h : Data e m a s 22)
    (b : (x m a).Bounded) (left : get s 6 = addr (x m a).left)
    (earliest : get s 7 = addr (x m a).earliest) (first : get s 3 = addr (x m a).first) :
    ∃ t, Data e m a t 25 ∧ Segment e s t [ev e 22,ev e 23,ev e 24] ∧
      get t 3 = addr (x m a).epoch ∧ get t 6 = addr (x m a).available := by
  obtain ⟨u,hu,wu,ps,mu,ru⟩ := compareStep ha h.ready (by decide) 7 3 rfl
  have carry : u.pstate.c = decide ((x m a).first ≤ (x m a).earliest) := by
    rw [ps,subC,first,earliest,natAddr b.earliest,natAddr b.first]
  let v := (put u 3 (addr (x m a).epoch)).advancePC
  let t := (put v 6 (addr (x m a).available)).advancePC
  let op := Instr.condSelect .W64 .CSEL (r 3) (r 7) (r 3) .CS
  let op' := Instr.condSelect .W64 .CSEL (r 6) (r 2) (r 6) .CC
  have cpu : e.prog.evalInst op u = v := by
    change (put u 3 (if u.pstate.c then get u 7 else get u 3)).advancePC = _
    rw [carry,ru,ru,first,earliest]
    unfold v Input.epoch
    split
    next yes => rw [max_eq_left (of_decide_eq_true yes)]
    next no => rw [max_eq_right (by simp at no;omega)]
  have cpu' : e.prog.evalInst op' v = t := by
    change (put v 6 (if !u.pstate.c then get v 2 else get v 6)).advancePC = _
    rw [carry,show get v 2 = get s 2 from ru 2,show get v 6 = get s 6 from ru 6,h.rate,left]
    unfold t Input.available Input.epoch
    have iff : (!decide ((x m a).first ≤ (x m a).earliest)) = true ↔
        (x m a).earliest < max (x m a).earliest (x m a).first := by simp
    simp only [iff]
    split <;> rfl
  have rest (j k : Nat) (hj : 18 ≤ j) (u : j ≤ 28) (hk : k ≤ 6) :
      BitVec.ofNat 5 j ≠ BitVec.ofNat 5 k := by
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have hv : Ready e 24 v := by
    refine ⟨forward (s:=put u 3 _) hu.pc,hu.running,hu.sp,?_,hu.stable⟩
    intro j l r
    unfold v;rw [getNext,getPutOther _ _ _ _ (rest j 3 l r (by decide)),hu.saved j l r]
  have ht : Ready e 25 t := by
    refine ⟨forward (s:=put v 6 _) hv.pc,hv.running,hv.sp,?_,hv.stable⟩
    intro j l r
    unfold t;rw [getNext,getPutOther _ _ _ _ (rest j 6 l r (by decide)),hv.saved j l r]
  have wv := one ha hu (by decide) (op:=op) rfl rfl rfl cpu [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  have wt := one ha hv (by decide) (op:=op') rfl rfl rfl cpu' [] (Event.mk.injEq .. |>.mpr ⟨hv.pc,hv.sp,rfl,rfl⟩)
  refine ⟨t,h.carry ht mu ?_,wu.join (wv.join wt),rfl,rfl⟩
  intro j hj
  rcases hj with rfl|rfl|rfl|rfl|rfl <;> exact ru _

theorem compareAmount (ha : admitted e m a) (h : Data e m a s 25)
    (b : (x m a).Bounded) (av : get s 6 = addr (x m a).available) :
    ∃ t, Data e m a t (if (x m a).amount ≤ (x m a).available then 39 else 27) ∧
      Segment e s t [ev e 25,ev e 26] ∧ ∀ j, get t j = get s j := by
  obtain ⟨u,hu,wu,ps,mu,ru⟩ := compareStep ha h.ready (by decide) 1 6 rfl
  have test : ConditionHolds .LS u.pstate = true ↔ (x m a).amount ≤ (x m a).available := by
    rw [ps,ConditionHolds,subC,subZ,Bool.not_eq_true',Bool.and_eq_false_iff,
      Bool.not_eq_false',beq_iff_eq,decide_eq_false_iff_not]
    rw [← show (get s 1).toNat = (x m a).amount by rw [h.amount,natAddr b.amount],
      ← show (get s 6).toNat = (x m a).available by rw [av,natAddr (Input.availableLt b)]]
    bv_omega
  obtain ⟨t,ht,wt,mt,rt⟩ := branch ha hu (by decide) .LS 52 (j:=39)
    (by rw [atPC,BitVec.add_assoc];rfl) rfl _ test
  have eq (j : Nat) := (rt j).trans (ru j)
  exact ⟨t,h.carry ht (mt.trans mu) (fun j _ => eq j),wu.join wt,eq⟩

end Lantern.Proofs.ARM64.ConsolidationUpdate
