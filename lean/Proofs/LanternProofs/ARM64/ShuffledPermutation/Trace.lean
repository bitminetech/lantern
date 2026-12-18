import LanternProofs.ARM64.ShuffledPermutation.Loop

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)



def limitLog (e : Env) (a : Args) := initial e a ++ [ev e 12,ev e 13]
def workLog (e : Env) (a : Args) := limitLog e a ++ [ev e 14,ev e 15] ++
  [ev e 16,ev e 17,ev e 18 (rd a.work 8),ev e 19,ev e 20]
def capacityLog (e : Env) (a : Args) := workLog e a ++
  [ev e 21,ev e 22,ev e 23 (rd a.out 8),ev e 24,ev e 25]
def headLog (e : Env) (a : Args) := capacityLog e a ++ metadata e a ++ [ev e 29]
def bodyLog (e : Env) (a : Args) (n : Nat) :=
  headLog e a ++ [ev e 30,ev e 31] ++ identityLog e a n ++ seedCopy e a
def ending (e : Env) := [ev e 43,ev e 44] ++ closing .ok e

def trace (e : Env) (a : Args) (n : Nat) (v : Seed) (log : List Event) :=
  if n ≤ 2^40 then
    if 8+32*buckets n ≤ a.workBytes then
      if 24+8*n ≤ a.outBytes then
        if n = 0 then log = headLog e a ++ closing .ok e
        else ∃ tail, History e a v n (rounds a.preset) tail ∧ log = bodyLog e a n ++ tail ++ ending e
      else log = capacityLog e a ++ closing .short e
    else log = workLog e a ++ closing .short e
  else log = limitLog e a ++ closing .invalid e

theorem executeValid (ha : admitted e m a) (l : Layout m a n) (h : Ready e 26 s)
    (args : Inputs a n s) (bc : get s 26 = addr (buckets n)) (sv : Saved e s.mem.read8)
    (orig : Original e m s.mem.read8) (start : Segment e e.state s (capacityLog e a)) :
    ∃ f log, Walk e e.state f log ∧ Completed e m a f ∧ trace e a n (seedAt m a.seed) log := by
  obtain ⟨u,hu,q,au,bu,su,fu,heads⟩ := writeHeaders l ha h args sv orig bc
  obtain ⟨w,hw,p,mw,rw'⟩ := ifEmpty ha hu au l.limit
  have front : Segment e e.state w (headLog e a) := (start.join q).join p
  rw [← mw] at su fu heads
  by_cases empty : n = 0
  · rw [ite_eq_left empty] at hw
    obtain ⟨f,fin,post⟩ := publish ha l hw su fu heads (by intro k hk;omega)
    refine ⟨f,_,front fin,post,?_⟩
    rw [trace,ite_eq_left l.limit,ite_eq_left l.enough.1,ite_eq_left l.enough.2,ite_eq_left empty]
  rw [ite_eq_right empty] at hw
  have pos : 0 < n := by omega
  obtain ⟨s32,h32,p30,pr,x⟩ := setupArray ha hw (au.keep (fun k _ _ => rw' k))
    ((rw' _).trans bu) su fu heads
  obtain ⟨s36,h36,p32,pr',_,arr⟩ := initLoop l ha h32 pr x pos (Nat.le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl _)] at h36
  obtain ⟨s43,h43,p36,cycle,table⟩ := toCycle l ha h36 pr' arr
  have path : Segment e e.state s43 (bodyLog e a n) := ((front.join p30).join p32).join p36
  obtain ⟨t,log,ht,body,hist,final⟩ := repeatRounds l ha pos ⟨h43,cycle⟩ table (Nat.le_refl _)
  obtain ⟨out,ho,last,mem⟩ := roundCheck ha ht (Nat.le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl _)] at ho
  obtain ⟨f,fin,post⟩ := publish ha l ho.toReady ho.regs ho.frame ho.heads (by rw [mem];exact final)
  refine ⟨f,_,(path.join body) (last fin),post,?_⟩
  rw [trace,ite_eq_left l.limit,ite_eq_left l.enough.1,ite_eq_left l.enough.2,ite_eq_right empty]
  exact ⟨log,hist,rfl⟩

theorem execute (he : Entry m a) (ha : admitted e m a) :
    ∃ f log, Walk e e.state f log ∧ Completed e m a f ∧
      trace e a (u64At m a.count) (seedAt m a.seed) log := by
  let n := u64At m a.count
  obtain ⟨s12,h12,p,a12,sv,orig,lim⟩ := beginWalk he ha
  obtain ⟨s14,h14,q,m14,a14⟩ := checkLimit ha h12 a12 lim (GetRandaoMix.u64At_lt _ _)
  have first : Segment e e.state s14 (limitLog e a) := p.join q
  rw [← m14] at sv orig
  by_cases small : n ≤ 2^40
  case neg =>
    rw [ite_eq_right small] at h14
    obtain ⟨f,fin,post⟩ := reject he ha (z := .invalid) h14 sv orig (.inl ⟨rfl,small⟩)
    exact ⟨f,_,first fin,post,by rw [trace,ite_eq_right small]⟩
  rw [ite_eq_left small] at h14
  obtain ⟨s16,h16,p14,m16,a16,b16⟩ := countBuckets ha h14 a14 small
  rw [← m16] at sv orig
  obtain ⟨s21,h21,p16,m21,a21,b21⟩ := checkWork he ha h16 a16 small orig b16
  have second : Segment e e.state s21 (workLog e a) := (first.join p14).join p16
  rw [← m21] at sv orig
  by_cases work : 8+32*buckets n ≤ a.workBytes
  case neg =>
    rw [ite_eq_right work] at h21
    obtain ⟨f,fin,post⟩ := reject he ha (z := .short) h21 sv orig (.inr ⟨rfl,small,fun h => work h.1⟩)
    exact ⟨f,_,second fin,post,by rw [trace,ite_eq_left small,ite_eq_right work]⟩
  rw [ite_eq_left work] at h21
  obtain ⟨s26,h26,p21,m26,a26,b26⟩ := checkOut he ha h21 a21 small orig b21
  have third : Segment e e.state s26 (capacityLog e a) := second.join p21
  rw [← m26] at sv orig
  by_cases out : 24+8*n ≤ a.outBytes
  · rw [ite_eq_left out] at h26
    exact executeValid ha ⟨he,rfl,small,work,out⟩ h26 a26 b26 sv orig third
  · rw [ite_eq_right out] at h26
    obtain ⟨f,fin,post⟩ := reject he ha (z := .short) h26 sv orig (.inr ⟨rfl,small,fun h => out h.2⟩)
    exact ⟨f,_,third fin,post,by rw [trace,ite_eq_left small,ite_eq_left work,ite_eq_right out]⟩

end Lantern.ARM64.ShuffledPermutation
