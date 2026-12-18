import LanternProofs.X86_64.ConsolidationUpdate.Product

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open ChurnQueue (Input)
def calcLog (e : Env) (y : Input) :=
  selectLog e ++ if y.amount ≤ y.available then subLog e else
  zeroLog e ++ if y.rate = 0 then [] else moreLog e ++
    if 2^64 ≤ y.advanced then [] else prodLog e ++
    if y.product < 2^64 then addLog e ++
      (if 2^64 ≤ y.enough then [] else subLog e)
    else []

def Computed (e : Env) (m : Memory) (a : Args) (t : Cpu) :=
  match (x m a).evaluate with
  | .error _ => Base e m a t 196
  | .ok (epoch,left) => Data e m a t 165 ∧ t.regs.get .rsi = addr epoch ∧ t.regs.get .rcx = addr left ∧
      epoch < 2^64 ∧ left < 2^64

theorem compute (ha : admitted e m a) (b : (x m a).Bounded) (h : Data e m a s 106)
    (first : s.regs.get .rsi = addr (x m a).first) (earliest : s.regs.get .rax = addr (x m a).earliest)
    (left : s.regs.get .rcx = addr (x m a).left) :
    ∃ t, Segment e s t (calcLog e (x m a)) [] ∧ Computed e m a t := by
  obtain ⟨v,wv,hv,v3,v6⟩ := selectQueue ha b h first earliest left
  unfold calcLog Computed Input.evaluate
  by_cases le : (x m a).amount ≤ (x m a).available
  · simp only [ite_eq_left le] at hv ⊢
    obtain ⟨t,wt,ht,t3,t6⟩ := subtract ha hv v6 le
    exact ⟨t,wv.join wt,ht,t3.trans v3,t6,Input.epochLt b,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Input.availableLt b)⟩
  have gt := Nat.lt_of_not_ge le
  simp only [ite_eq_right le] at hv ⊢
  obtain ⟨w,ww,d,w3,w6⟩ := zeroCheck ha b hv v3 v6
  have pre := wv.join ww
  by_cases zero : (x m a).rate = 0
  · simp only [zero,ite_true,List.append_nil] at d ⊢
    exact ⟨w,pre,d.toBase⟩
  simp only [ite_eq_right zero] at d ⊢
  obtain ⟨p,wp,hp,p3,p6,p10⟩ := divide ha b d w3 w6 gt zero
  have pp := pre.join wp
  by_cases over : 2^64 ≤ (x m a).advanced
  · rw [ite_eq_left over] at hp
    simp only [ite_eq_left over, Nat.not_lt_of_ge over,false_and,ite_false,List.append_nil]
    exact ⟨p,pp,hp.toBase⟩
  rw [ite_eq_right over] at hp
  have ad := Nat.lt_of_not_ge over
  simp only [ite_eq_right over,ad,true_and]
  obtain ⟨q,wq,hq,q3,q6,q11⟩ := product ha b hp gt p10 p3 p6
  have pq := pp.join wq
  by_cases mul : (x m a).product < 2^64
  · rw [ite_eq_right (fun f => f mul)] at hq
    simp only [mul,ite_true,true_and]
    obtain ⟨r',wr',hr,r3,r6⟩ := addAmount ha b hq mul (q11 mul) q3 q6
    have pr := pq.join wr'
    by_cases sum : 2^64 ≤ (x m a).enough
    · rw [ite_eq_left sum] at hr
      simp only [ite_eq_left sum,ite_eq_right (Nat.not_lt_of_ge sum),List.append_nil]
      exact ⟨r',pr,hr.toBase⟩
    rw [ite_eq_right sum] at hr
    simp only [ite_eq_right sum,ite_eq_left (Nat.lt_of_not_ge sum)]
    have cov := Input.covers gt (Nat.pos_of_ne_zero zero)
    obtain ⟨t,wt,ht,t3,t6⟩ := subtract ha hr r6 cov
    exact ⟨t,pr.join wt,ht,t3.trans r3,t6,
      ad,Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_not_ge sum)⟩
  · rw [ite_eq_left mul] at hq
    simp only [mul,false_and,ite_false,List.append_nil]
    exact ⟨q,pq,hq.toBase⟩

end Lantern.Proofs.X86_64.ConsolidationUpdate
