import LanternProofs.ARM64.ConsolidationUpdate.Add
import LanternProofs.ARM64.ConsolidationUpdate.Product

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
def calcLog (e : Env) (y : Input) :=
  [ev e 22,ev e 23,ev e 24,ev e 25,ev e 26] ++
  if y.amount ≤ y.available then [ev e 39] else
  [ev e 27] ++ if y.rate = 0 then [] else
  [ev e 28,ev e 29,ev e 30,ev e 31,ev e 32,ev e 33] ++
    if 2^64 ≤ y.advanced then [] else [ev e 34,ev e 35,ev e 36] ++
    if y.product < 2^64 then [ev e 37,ev e 38] ++
      (if 2^64 ≤ y.enough then [] else [ev e 39])
    else []

def Computed (e : Env) (m : Reference.Memory) (a : Args) (t : State) :=
  match (x m a).evaluate with
  | .error _ => Base e m a t 44
  | .ok (epoch,left) => Data e m a t 40 ∧ get t 3 = addr epoch ∧ get t 6 = addr left ∧
      epoch < 2^64 ∧ left < 2^64

theorem compute (ha : admitted e m a) (h : Data e m a s 22) (b : (x m a).Bounded)
    (left : get s 6 = addr (x m a).left) (earliest : get s 7 = addr (x m a).earliest)
    (first : get s 3 = addr (x m a).first) :
    ∃ t, Segment e s t (calcLog e (x m a)) ∧ Computed e m a t := by
  let y := x m a
  obtain ⟨u,hu,wu,u3,u6⟩ := select ha h b left earliest first
  obtain ⟨v,hv,wv,rv⟩ := compareAmount ha hu b u6
  have v3 := (rv 3).trans u3
  have v6 := (rv 6).trans u6
  have prefix' := wu.join wv
  unfold calcLog Computed Input.evaluate
  by_cases le : y.amount ≤ y.available
  · simp only [show (x m a).amount ≤ (x m a).available from le,ite_true] at hv ⊢
    obtain ⟨t,ht,wt,t6,t3⟩ := subtract ha hv v6 le
    exact ⟨t,prefix'.join wt,ht,t3.trans v3,t6,Input.epochLt b,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Input.availableLt b)⟩
  have gt : (x m a).available < (x m a).amount := Nat.lt_of_not_ge le
  simp only [ite_eq_right (Nat.not_le.mpr gt)] at hv ⊢
  obtain ⟨w,hw,ww,mw,rw'⟩ := branch27 ha hv.ready ((x m a).rate = 0) (by rw [hv.rate];exact addrZero b.rate)
  have d := hv.carry hw mw (fun j _ => rw' j)
  have pre := prefix'.join ww
  by_cases zero : (x m a).rate = 0
  · simp only [zero,ite_true] at d ⊢
    exact ⟨w,pre,d.toBase⟩
  simp only [ite_eq_right zero] at d ⊢
  obtain ⟨z,hz,wz,z10,z3,z6⟩ := divide ha d b ((rw' 6).trans v6) gt zero
  obtain ⟨p,hp,wp,p3,rp⟩ := checkedAdd ha hz (by decide) 3 10 (by decide) 44
    (by rw [atPC,BitVec.add_assoc];rfl) rfl rfl (Input.epochLt b) (Input.moreLt b gt)
    (z3.trans ((rw' 3).trans v3)) z10
  have pp := pre.join (wz.join wp)
  change Data e m a p (if 2^64 ≤ (x m a).advanced then 44 else 34) at hp
  by_cases over : 2^64 ≤ (x m a).advanced
  · rw [ite_eq_left over] at hp
    simp only [ite_eq_left over, Nat.not_lt_of_ge over,false_and,ite_false]
    exact ⟨p,pp,hp.toBase⟩
  rw [ite_eq_right over] at hp
  have ad := Nat.lt_of_not_ge over
  simp only [ite_eq_right over,ad,true_and]
  obtain ⟨q,hq,wq,q11,q3,q6⟩ := product ha hp b gt ((rp 10 (by decide) (by decide)).trans z10)
  have pq := pp.join wq
  by_cases mul : (x m a).product < 2^64
  · rw [ite_eq_right (not_not.mpr mul)] at hq
    simp only [mul,ite_true,true_and]
    have av := q6.trans ((rp 6 (by decide) (by decide)).trans (z6.trans ((rw' 6).trans v6)))
    obtain ⟨r',hr,wr',r6,rr⟩ := checkedAdd ha hq (by decide) 6 11 (by decide) 24
      (by rw [atPC,BitVec.add_assoc];rfl) rfl rfl (Input.availableLt b) mul av q11
    have pr := pq.join wr'
    change Data e m a r' (if 2^64 ≤ (x m a).enough then 44 else 39) at hr
    by_cases sum : 2^64 ≤ (x m a).enough
    · rw [ite_eq_left sum] at hr
      simp only [ite_eq_left sum,ite_eq_right (Nat.not_lt_of_ge sum)]
      exact ⟨r',pr,hr.toBase⟩
    rw [ite_eq_right sum] at hr
    simp only [ite_eq_right sum,ite_eq_left (Nat.lt_of_not_ge sum)]
    have cov := Input.covers gt (Nat.pos_of_ne_zero zero)
    obtain ⟨t,ht,wt,t6,t3⟩ := subtract ha hr (n:=(x m a).enough) r6 cov
    exact ⟨t,pr.join wt,ht,t3.trans ((rr 3 (by decide) (by decide)).trans (q3.trans p3)),t6,
      ad,Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_not_ge sum)⟩
  · rw [ite_eq_left mul] at hq
    simp only [mul,false_and,ite_false]
    exact ⟨q,pq,hq.toBase⟩

end Lantern.Proofs.ARM64.ConsolidationUpdate
