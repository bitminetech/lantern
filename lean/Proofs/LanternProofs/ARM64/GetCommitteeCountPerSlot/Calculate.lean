import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Phases

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

structure Calculated (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (s t : State) : Prop where
  before : Before (stack e.env) m t.mem.read8
  saved : Saved e s t
  value : get t 9 = addr (answer m a)
  sp : t.sp = addr (frame e)
  out : get t 22 = addr a.out
  k18 : get t 18 = get e.state 18

theorem calculated {b₀ : State} (b : Anchor e a b₀) (prev : Before (stack e.env) m b₀.mem.read8)
    (sv : Saved e s b₀) (fx : Fixed e b₀ t) (value : get t 9 = addr (answer m a)) :
    Calculated e m a s t :=
  ⟨by rw [fx.mem];exact prev,by unfold Saved;rw [fx.mem];exact sv,value,fx.sp,
    fx.k22.trans b.out,fx.k18.trans b.k18⟩

inductive Computation (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (s t : State) : List Event → Prop where
  | direct (absent : a.cache = 0)
    : Computation e m a s t (testCacheLog e ++ fallbackLog e m a)
  | overflow (present : a.cache ≠ 0) (failed : failedSeed m a = true)
    {c d : State} {x : List Event}
    (seeded : SeedEvidence e m a c d x)
    : Computation e m a s t ((testCacheLog e ++ seedStage e x) ++ fallbackLog e m a)
  | checked (present : a.cache ≠ 0) (ok : failedSeed m a = false)
    {c d f g : State} {i : Nat} {x y z : List Event}
    (seeded : SeedEvidence e m a c d x) (keyed : KeyEvidence e m a d f y)
    (searched : FindEvidence e m a f g i z) (pick : Selection m g.mem.read8 a (area e) i)
    : Computation e m a s t
      ((((testCacheLog e ++ seedStage e x) ++ keyStage e y) ++ findStage e a z) ++ lookupLog e m a i)

theorem cacheZero (he : Entry m a) : addr a.cache = 0 ↔ a.cache = 0 := by
  constructor
  · intro eq
    by_contra bad
    have c := he.cache
    rw [ite_eq_right bad] at c
    have bound := c.strideBound.2
    have zero := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.cache < 2^64)] at zero
    exact bad zero
  · intro eq;rw [eq];rfl

theorem calculate (ha : Admitted e m a) (he : Entry m a)
    (h : Ready e (beforeCopy e 10) s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read8) :
    ∃ t l, Ready e (pos e 16) t ∧ Segment e s t l ∧
      Computation e m a s t l ∧ Calculated e m a s t := by
  obtain ⟨c,hc,l₀,mem,ac⟩ := testCache ha h base (a.cache = 0)
    (by rw [base.cache];exact cacheZero he)
  have bc : Before (stack e.env) m c.mem.read8 := by rw [mem];exact before
  have sc : Saved e s c := by unfold Saved;rw [mem];exact Saved.refl _ _
  by_cases absent : a.cache = 0
  · rw [ite_eq_left absent] at hc
    obtain ⟨t,ht,w,fx,ans⟩ := fallback ha he hc bc ac.sp ac.state ac.ep
    exact ⟨t,_,ht,Segment.join l₀ w,
      .direct absent,calculated ac bc sc fx ans⟩
  rw [ite_eq_right absent] at hc
  obtain ⟨d,x,hd,l₁,ex,bd,sd,ad,ok⟩ := seedPhase ha he hc ac bc
  have first := Segment.join l₀ l₁
  cases flag : failedSeed m a with
  | true =>
    rw [ite_eq_left flag] at hd
    obtain ⟨t,ht,w,fx,ans⟩ := fallback ha he hd bd ad.sp ad.state ad.ep
    exact ⟨t,_,ht,first.join w,
      .overflow absent flag ex,calculated ad bd (sc.trans sd) fx ans⟩
  | false =>
    rw [ite_eq_right (by rw [flag];decide : ¬failedSeed m a = true)] at hd
    obtain ⟨f,y,hf,l₂,ey,bf,sf,af,key⟩ := keyPhase ha he hd ad bd (ok flag)
    obtain ⟨g,i,z,hg,l₃,ez,bg,sg,ag,pick⟩ := findPhase ha he hf af bf absent key
    obtain ⟨t,ht,w,fx,ans⟩ := lookupPath ha he hg bg ag.sp ag.state ag.ep pick
    exact ⟨t,_,ht,((first.join l₂).join l₃).join w,
      .checked absent flag ex ey ez pick,calculated ag bg (((sc.trans sd).trans sf).trans sg) fx ans⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
