import LanternProofs.ConsolidationCall
import LanternProofs.ARM64.ConsolidationUpdate.Pop
import LanternProofs.ARM64.ConsolidationUpdate.Branch
import LanternProofs.ARM64.ConsolidationUpdate.Resume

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


structure Base (e : Env) (m : Reference.Memory) (a : Args) (s : State) (i : Nat) : Prop where
  ready : Ready e i s
  saved : savedRegs e s.mem.read8
  outside : Original e m s.mem.read8
  out : get s 4 = addr a.out
  verdict : get s 5 = addr a.verdict

theorem Base.carry {j : Nat} (h : Base e m a s i) (ht : Ready e j t)
    (same : t.mem = s.mem) (eq : ∀ k, k = 4 ∨ k = 5 → get t k = get s k) :
    Base e m a t j :=
  ⟨ht,same.symm ▸ h.saved,same.symm ▸ h.outside,
    (eq 4 (by decide)).trans h.out,(eq 5 (by decide)).trans h.verdict⟩

def code (m : Reference.Memory) (a : Args) := BalanceCall.status m a.toBalance

def gateLog (e : Env) (m : Reference.Memory) (a : Args) :=
  [ev e 8,ev e 9] ++ if code m a = Status.BUFFER_TOO_SMALL then []
    else [ev e 10 (slots e false 32),ev e 11]

def Gate (e : Env) (m : Reference.Memory) (a : Args) (t : State) : Prop :=
  if code m a = Status.BUFFER_TOO_SMALL then
    Ready e 47 t ∧ savedRegs e t.mem.read8 ∧ Original e m t.mem.read8 ∧ (get t 0).toNat = Status.BUFFER_TOO_SMALL
  else if code m a = Status.OK then
    Base e m a t 12 ∧ Saved e t.mem.read8 ∧ HoldsU64 t.mem.read8 (tmp e) (rate .consolidation m a)
  else Base e m a t 44

theorem gate (ha : admitted e m a) (h : Resume e m a s) :
    ∃ t, Segment e s t (gateLog e m a) ∧ Gate e m a t := by
  obtain ⟨u,hu,wu,test,mu,ru⟩ := checkSmall ha h.ready
  obtain ⟨v,hv,wv,mv,rv⟩ := branch ha hu (by decide) .EQ 152 (j:=47)
    (by rw [atPC,BitVec.add_assoc];rfl) rfl (code m a = Status.BUFFER_TOO_SMALL)
    (by change u.pstate.z = true ↔ _;rw [test,h.status];rfl)
  have zm : v.mem = s.mem := mv.trans mu
  have z : (get v 0).toNat = code m a := by rw [rv,ru];exact h.status
  by_cases small : code m a = Status.BUFFER_TOO_SMALL
  · rw [ite_eq_left small] at hv
    refine ⟨v,?_,?_⟩
    · rw [gateLog,ite_eq_left small,List.append_nil]
      exact wu.join wv
    · rw [Gate,ite_eq_left small]
      exact ⟨hv,zm.symm ▸ h.saved.1,zm.symm ▸ h.outside,z.trans small⟩
  rw [ite_eq_right small] at hv
  obtain ⟨w,hw,ww,mw,r4,r5,rw'⟩ := restore ha hv (by decide) (zm.symm ▸ h.saved) (n:=2)
    (by decide) (by decide) rfl
  have zw : (get w 0).toNat = code m a := by
    rw [rw' 0 (by decide) (by decide) (by decide),z]
  obtain ⟨t,ht,wt,mt,rt⟩ := branch11 ha hw (code m a ≠ Status.OK) (by
    rw [← zw]
    change _ ↔ (get w 0).toNat ≠ 0
    exact not_congr ⟨fun hx => congrArg BitVec.toNat hx,fun hx => BitVec.eq_of_toNat_eq hx⟩)
  have mem := mt.trans (mw.trans zm)
  have b : Base e m a t (if code m a ≠ Status.OK then 44 else 12) :=
    ⟨ht,mem.symm ▸ h.saved.1,mem.symm ▸ h.outside,(rt 4).trans (r4.trans (ha.2.argRegs 4 (by change 4 < 6;decide))),
      (rt 5).trans (r5.trans (ha.2.argRegs 5 (by change 5 < 6;decide)))⟩
  refine ⟨t,?_,?_⟩
  · rw [gateLog,ite_eq_right small]
    exact (wu.join wv).join (ww.join wt)
  · rw [Gate,ite_eq_right small]
    split
    next ok =>
      rw [ite_eq_right (not_not.mpr ok)] at b
      exact ⟨b,mem.symm ▸ h.saved,mem.symm ▸ h.rateAt (h.status.trans ok)⟩
    next bad =>
      rw [ite_eq_left bad] at b
      exact b

end Lantern.Proofs.ARM64.ConsolidationUpdate
